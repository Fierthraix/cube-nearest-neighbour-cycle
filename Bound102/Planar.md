# A self-contained planar input

For any 19 real points in the closed unit square, two with different indices have distance less than 0.2896. The Lean hypothesis **BoxLP.Layers.Square19** only requires the corresponding weak upper bound.

The value reported for the best minimum distance is about 0.289542. See [Peikert, Würtz, Monagan and de Groot](https://doi.org/10.1007/BFb0113271), [Nurmela and Östergård, §3](https://link.springer.com/content/pdf/10.1007/PL00009472.pdf#page=10) and the [Packomania table](https://www.packomania.com/csq/csq.html). The lower cutoff in Table 3 of Nurmela and Östergård is unsuitable as an upper bound. For the present application the following independent, weaker exclusion suffices. It does not require results from those papers.

## Exclusion with closed boxes

Scale by 1,000,000 and put Q = 289600². Suppose every pair of distinct indices has squared distance at least Q. The 25 closed squares of the regular 5 by 5 grid cover the domain. Each has squared diameter 2·200000² < Q. Assign each point to any one containing square. The assigned squares must be distinct, even for points on boundaries. Permuting point labels does not change feasibility. Thus [Square19.cpp](Square19.cpp) need only enumerate the 177,100 subsets of size 19. Each subset initializes 19 closed boxes with integer endpoints containing the possible **real** coordinates.

Consider two boxes A and B and one coordinate. Let d be the greatest possible absolute difference on the other coordinate. If d² < Q then the chosen coordinates must differ by at least √(Q−d²), hence at least r = floor √(Q−d²). The integer r is checked by squaring both r and r+1. The floating estimate cannot affect acceptance of a wrong root. A ceiling would in general be unsound.

If both orders permit a difference at least r, leave the intervals alone. If neither does, reject. If the only possible order is b ≥ a+r, replace the lower endpoint of B by max(L_B,L_A+r) and the upper endpoint of A by min(U_A,U_B−r). These operations preserve all feasible tuples. A fixed limit of 500 passes only limits pruning. Also reject any pair whose sum of squared greatest possible coordinate differences is less than Q.

If still undecided, bisect an interval wider than one at the floor of its midpoint. Check both closed children, whose union covers the parent. The score in the program only selects the interval. An exhausted leaf without an exclusion or a depth limit failure stops the checker with an error. Passing requires every leaf to have been excluded. All coordinates remain between 0 and one million. Signed 64-bit integers suffice for the geometry and for the score, bounded by 18·1000·10¹² for each interval. A successful run reaches maximum depth 79 with 1,856,512 nodes.

A separate reviewer ran the same type of exhaustive exclusion at the less demanding threshold Q = 83,916,000,000 and also checked symmetry-reduced patterns. The stronger bound above is the one checked by the supplied source. No integer grid assumption is made on the points.
