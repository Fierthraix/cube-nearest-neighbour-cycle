# A closed cycle of 87 equally spaced nearest neighbours

Herman Tulleken's [question and Update 1](https://math.stackexchange.com/q/5155938) ask how many cyclically ordered points can fit in the unit cube with separation d = 0.3 and the predecessor and successor as the closest two, specifically whether 64 can be beaten.

**Result.** There exist 87 distinct points in the open unit cube such that exactly the two cyclic neighbours are at Euclidean distance 3/10 from each point. Every other distance is strictly greater. The Fourier upper bound (a separate partial formalization, not included here) gives 87 ≤ N ≤ 105. The exact maximum is not established. Connecting successive points by segments, including the last to the first, gives a closed polygonal curve in the cube. If two nonadjacent segments crossed, the nearer endpoint of each would be at most half an edge from the intersection. This would force a forbidden shorter pair, or equality with both segments collinear and overlapping. Collinear overlap also violates separation. The Lean statement concerns the ordered points.

## Discovery and exact input

Reinhard Meier's comments suggest perturbing a packing. The initial positions used here came from N = 87 in [Eckard Specht's Packomania cube table](https://www.packomania.com/scu/scu.html), reference [27], credited there to WenQi Huang and Liang Yu. The file was scu87.txt in the [coordinate archive](https://www.packomania.com/scu/txt/scu_coords.tar.gz). That entry is an unconstrained packing. No optimality assumption about it is used.

I rescaled the centres to a unit box. A small mixed integer program chose a degree-two spanning graph on nearby pairs, adding constraints across disconnected components until a cycle remained. I then moved the points by box-constrained least squares to target edge lengths 0.30015 and penalize nonedges shorter than 0.3003. This search produced a seed. The optional [search script](SearchCube.py) can be run with Python, NumPy and SciPy from a directory containing scu87.txt, using **python3 SearchCube.py 87**. With NumPy 1.26.4 and SciPy 1.11.4 the search reproduced the stored seed byte for byte on this machine. The SHA-256 digest of the input scu87.txt was `4316d333d2f89c7a5774ac7de0c9c50186913223bdbc04a0bfe0748fd2732f73`. Numerical optimizers may return different seeds. Neither the search nor the external data is needed to replay the proof.

[LoopData.lean](LoopData.lean) gives the exact integer coordinates pᵢ in cycle order, with 0 ≤ i < 87 and coordinates between 0 and 10⁶. The kernel checks all 3,741 unordered pairs. Squared edge lengths are between 90,089,527,902 and 90,090,534,485. Squared nonedge lengths are at least 90,179,901,758. Dividing by 10⁶ already yields the two-nearest property if ties between the two neighbours are optional. The issue of exact equal distances takes one more argument.

## Correction to exactly equal edge lengths

All subscripts are cyclic. Set eᵢ = pᵢ₊₁ − pᵢ and vᵢ = eᵢ except v₃₁ = 0.93 e₃₁. This single change controls the coefficient near an almost straight turn. Define Aᵢ = 2 eᵢ·vᵢ and Bᵢ = 2 eᵢ·vᵢ₊₁. [LoopGeometry.lean](LoopGeometry.lean) lifts the integer certificates to the real Euclidean space and proves

- Aᵢ ≥ 160,000,000,000 and |Bᵢ| ≤ 0.94 Aᵢ,
- ‖vᵢ‖ ≤ 310,000 and each nonedge has length at least 300,290.

The turn test uses 2 eᵢ·eᵢ₊₁ = ‖pᵢ₊₂−pᵢ‖² − ‖eᵢ‖² − ‖eᵢ₊₁‖². All tests are integer inequalities.

For a real vector t of 87 parameters let uᵢ be tᵢ clipped to [−10⁻⁴,10⁻⁴]. Define δᵢ = uᵢvᵢ − uᵢ₊₁vᵢ₊₁. The update is

**Gᵢ(t) = (300150² − ‖eᵢ‖² + Bᵢuᵢ₊₁ − ‖δᵢ‖²)/Aᵢ.**

Each displacement has norm at most 31, so ‖δᵢ‖ ≤ 62. The first difference in the numerator has absolute value below 600,000. This makes |Gᵢ| ≤ 10⁻⁴. Clipping is 1-Lipschitz, so the variation of δᵢ is at most 620,000 times the sup norm of the parameter change. The squared norm varies by at most 124 times that amount. Hence a Lipschitz constant for G is

0.94 + 76,880,000/160,000,000,000 < 0.95.

[LoopFixed.lean](LoopFixed.lean) applies the contraction mapping theorem. At the fixed point clipping is inactive, and expanding the update gives ‖eᵢ + δᵢ‖ = 300150 exactly. Translate each pᵢ − tᵢvᵢ by (250,250,250) and divide by 1,000,500. All coordinates are strictly between zero and one. The edges have length 3/10 and every other distance is at least (300290−62)/1000500 > 3/10. [Cube.lean](Cube.lean) proves the existence theorem with adjacency expressed as addition in Fin 87.

[Cube87.csv](Cube87.csv) lists decimal approximations in cycle order. [Coordinates.py](Coordinates.py) regenerates them by iteration using Python's Decimal arithmetic. The CSV is a convenience for plotting. The exact objects are the fixed point and the integer seed in Lean.

