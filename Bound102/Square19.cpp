// Integer-box proof for real planar points. Build without -DNDEBUG.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#ifdef NDEBUG
#error "Run checks with assertions enabled."
#endif
using I = std::int64_t;
constexpr I unit=1000000, w=unit/5, Q=289600LL*289600;
static_assert(2*w*w<Q);
struct Axis { I lo, hi; };
using Box = std::array<Axis,2>;
using Set = std::array<Box,19>;
I sq(I n){ return n*n; }
I maxd(Axis a, Axis b){return std::max(a.hi-b.lo,b.hi-a.lo);}
I mind(Axis a, Axis b){return std::max<I>(0,std::max(a.lo-b.hi,b.lo-a.hi));}
I root(I n){
    I a=static_cast<I>(std::sqrt(double(n)));
    assert(0<=a && a<=unit);
    assert(sq(a)<=n && n<sq(a+1));
    return a;
}
I nodes=0, depth=0;
void exclude(Set p, I t){
    assert(t<500);
    ++nodes;
    depth=std::max(t,depth);
    for(int pass=0;pass<500;++pass){
        bool changed=false;
        for(int i=0;i<19;++i) for(int j=0;j<i;++j) for(int k=0;k<2;++k){
            I s=Q-sq(maxd(p[i][1-k],p[j][1-k]));
            if(s<=0) continue;
            I r=root(s);
            auto *a=&p[i][k], *b=&p[j][k];
            if(b->hi-a->lo>=r && a->hi-b->lo>=r) continue;
            if(b->hi-a->lo<r) std::swap(a,b);
            if(b->hi-a->lo<r) return;
            if(b->lo<a->lo+r){ b->lo=a->lo+r; changed=true; }
            if(a->hi>b->hi-r){ a->hi=b->hi-r; changed=true; }
            assert(a->lo<=a->hi && b->lo<=b->hi);
        }
        if(!changed) break;
    }
    I score[19][2]={};
    for(int i=0;i<19;++i) for(int j=0;j<i;++j){
        if(sq(mind(p[i][0],p[j][0]))+sq(mind(p[i][1],p[j][1]))>=Q) continue;
        I d[]={maxd(p[i][0],p[j][0]),maxd(p[i][1],p[j][1])};
        I slack=sq(d[0])+sq(d[1])-Q;
        if(slack<0) return;
        for(int v:{i,j}) for(int k=0;k<2;++k)
            score[v][k]+=1000*d[k]*(p[v][k].hi-p[v][k].lo)/(slack+1);
    }
    int a=-1,b=-1;
    I best=-1;
    for(int i=0;i<19;++i) for(int k=0;k<2;++k)
        if(p[i][k].hi-p[i][k].lo>1 && score[i][k]>best){
            best=score[i][k]; a=i; b=k;
        }
    if(a<0) throw std::runtime_error("Unresolved leaf");
    Set right=p;
    I mid=(p[a][b].lo+p[a][b].hi)/2;
    p[a][b].hi=mid;
    right[a][b].lo=mid;
    exclude(p,t+1);
    exclude(right,t+1);
}
int main(){
    std::array<int,25> f{};
    std::fill(f.end()-19,f.end(),1);
    I count=0;
    do {
        Set p{};
        int j=0;
        for(int i=0;i<25;++i) if(f[i]){
            I x=(i%5)*w, y=(i/5)*w;
            p[j++]={Axis{x,x+w},Axis{y,y+w}};
        }
        assert(j==19);
        exclude(p,0);
        ++count;
    } while(std::next_permutation(f.begin(),f.end()));
    assert(count==177100);
    std::cout<<"Square19: excluded "<<count<<" patterns at squared distance "<<Q
             <<"/10^12, nodes "<<nodes<<", maximum depth "<<depth<<"\n";
}
