// Upper Bernstein enclosures. Read arrays directly from Prepare.py on standard input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <limits>
#include <stdexcept>
#ifdef NDEBUG
#error "Assertions are mandatory"
#endif
using I = std::int64_t;
constexpr int K=20, N=K+1, count=N*N*N;
constexpr I target=9869580, mult=65536, lim=std::numeric_limits<I>::max()/(1LL<<K);
using Tensor=std::vector<I>;
using Q=std::array<I,N>;
using Grid=std::array<int,3>;
using Bounds=std::array<Q,3>;
std::array<I,21> visits{};
I choose[N][N]={};

void check(I x){assert(-lim<=x && x<=lim);}
void load(I* p, int n){
    std::cin.read(reinterpret_cast<char*>(p),sizeof(I)*n);
    assert(std::cin && std::cin.gcount()==I(sizeof(I))*n);
    for(int i=0;i<n;++i) check(p[i]);
}
I up(I x,I d){
    assert(d>0);
    return x/d+(x%d>0);
}
template<bool right> void halfline(const I* in,I* out,int stride){
    for(int j=0;j<=K;++j){
        I s=0;
        for(int i=0;i<=j;++i) s+=choose[j][i]*in[right?K-i:i];
        out[(right?K-j:j)*stride]=up(s,1LL<<j);
    }
}
template<bool right> void split(const Tensor& in, Tensor& out){
    for(int i=0;i<N*N;++i) halfline<right>(&in[i*N],&out[i],N*N);
}
void visit(const Tensor& u, const Bounds& q, Grid g, int depth, bool gap){
    ++visits.at(depth);
    if(*std::max_element(u.begin(),u.end())<=0) return;
    if(gap){
        I p=0;
        bool invalid=false;
        for(int i=0;i<count;++i) if(u[i]>0){
            I v=q[0][i/(N*N)]+q[1][i/N%N]+q[2][i%N]-target;
            if(v>=0){invalid=true;break;}
            p=std::max(p,up(mult*u[i],-v));
        }
        if(!invalid){
            for(int i=0;i<count;++i) if(u[i]<=0){
                I v=q[0][i/(N*N)]+q[1][i/N%N]+q[2][i%N]-target;
                if(v>0 && mult*u[i]+static_cast<__int128>(p)*v>0){invalid=true;break;}
            }
            if(!invalid) return;
        }
    }
    if(depth>=17){
        std::cerr<<"unresolved at depth "<<depth<<" index "<<g[0]<<" "<<g[1]<<" "<<g[2]
                 <<" max "<<*std::max_element(u.begin(),u.end())<<"\n";
        throw std::runtime_error("Unresolved cell");
    }
    std::array<Bounds,2> qchild{};
    if(gap) for(int i=0;i<3;++i){
        halfline<false>(q[i].data(),qchild[0][i].data(),1);
        halfline<true>(q[i].data(),qchild[1][i].data(),1);
    }
    Tensor x(count), y(count), z(count);
    for(int c=0;c<2;++c){
        if(c) split<true>(u,x); else split<false>(u,x);
        for(int b=0;b<2;++b){
            if(2*g[1]+b>2*g[2]+c) continue;
            if(b) split<true>(x,y); else split<false>(x,y);
            for(int a=0;a<2;++a){
                if(2*g[0]+a>2*g[1]+b) continue;
                if(a) split<true>(y,z); else split<false>(y,z);
                visit(z,{qchild[a][0],qchild[b][1],qchild[c][2]},
                      {2*g[0]+a,2*g[1]+b,2*g[2]+c},depth+1,gap);
            }
        }
    }
}
int main(){
    for(int i=0;i<N;++i){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;++j) choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        assert(std::accumulate(choose[i],choose[i]+N,I(0))==(1LL<<i));
    }
    Q q{};
    load(q.data(),N);
    for(int j=0;j<5;++j){
        Tensor u(count);
        load(u.data(),count);
        visits.fill(0);
        Grid g={int(j>=3),int(j>=2),int(j>=1)};
        if(j==4) g={0,0,0};
        visit(u,{q,q,q},g,0,j==4);
        std::cout<<"test "<<j<<" cells "<<std::accumulate(visits.begin(),visits.end(),I(0))<<" by depth";
        for(I v:visits) if(v) std::cout<<" "<<v;
        std::cout<<std::endl;
    }
    assert(std::cin.peek()==std::char_traits<char>::eof());
    std::cout<<"All five polynomial tests passed.\n";
}
