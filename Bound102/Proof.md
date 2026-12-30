# At most 102 separated points in the unit cube

**Theorem.** If p₁,…,pₙ belong to [0,1]³ and distinct indices give Euclidean distances at least 3/10, then n ≤ 102. This includes [Tulleken's cyclic problem](https://math.stackexchange.com/q/5155938) at d = 0.3. No ordering or neighbour constraint enters the upper bound.

The argument is computer-assisted. [Upper102.lean](Upper102.lean) gives the final deduction under three explicitly named hypotheses. The supporting arguments and finite checkers below discharge those hypotheses outside Lean. No preprint balance law or limiting packing-density hypothesis is needed.

## Layer count

Scale each point by x = (p − (1/2,1/2,1/2))/3. Each |xₖ| ≤ 1/6. Distinct points in the scaled box have squared distance at least 1/100. Let h(x) be the number of coordinates with |xₖ| > 211/1500. A hit places the original point at depth strictly less than 0.078 from a face of the cube. Count hits on different faces separately.

Project the points in one face layer orthogonally onto that face. Their squared distances are at least

0.3² − 0.078² = 0.083916 > 0.2896².

The [integer-box exclusion](Planar.md) proves that 19 points in a unit square cannot have this separation. Thus the layer has at most 18 points, and H = ∑ᵢ h(xᵢ) ≤ 108. In [Layers.lean](Layers.lean) the planar input is **Square19**. The projection and sum over six faces are **face_count** and **total_count**.

## The Fourier certificate

The 297 rows of [Layers.csv](Layers.csv) have integer entries a,b,c,w,m. A row represents the function φ(t) given by the mean, over all six permutations of (a,b,c) with multiplicity, of

cos(2πa t₁) cos(2πb t₂) cos(2πc t₃).

With λ = w/10⁹ > 0 and μ = m/10⁹ for that row define

F(t) = ∑ λφ(t), G(t) = ∑ λ(2μφ(t) − μ²).

For a linear form θ, expanding the nonnegative sum of squares

(∑ᵢ cos θ(xᵢ) − nμ)² + (∑ᵢ sin θ(xᵢ))²

gives ∑ᵢⱼ cos θ(xᵢ−xⱼ) ≥ n∑ᵢ (2μ cos θ(xᵢ) − μ²). The product of three cosines is an average of four cosines of linear forms with the last two signs varied. Average again over permutations and sum with the nonnegative weights. [Fourier.lean](Fourier.lean) proves

**n∑ᵢ G(xᵢ) ≤ ∑ᵢⱼ F(xᵢ−xⱼ).**

The mass is F(0) = 102845909811/10⁹ ≤ 102.85 by Lean kernel computation. Write β = 147288032/10⁹. The other two external inputs are as follows.

1. **LayerTest**. For |xₖ| ≤ 1/6, G(x) + β(h(x) − 108/103) ≥ 0.9998.
2. **UpperTest**. For |tₖ| ≤ 1/3 and ∑ₖ tₖ² ≥ 1/100, F(t) ≤ 0.001.

For n > 0 sum the tests and apply the Fourier inequality, allowing the 0.001 term also on the diagonal. Dividing by n yields **occupancy**,

0.9998 n − β(H − 108 n/103) ≤ 102.85 + 0.001 n.

For n ≥ 103 the correction on the left is nonnegative. But 103·(0.9998−0.001) = 102.8764 > 102.85. Thus n ≤ 102. Moreover, n ≥ 102 requires H > 100 even without the planar input. As H is an integer, 102 points would require at least 101 incidences and therefore at least one layer with 17 points or more.

## Why polynomial tests suffice

In both tests put uₖ = sin²(πtₖ), with t = x for the first test. On the relevant intervals uₖ is increasing in |tₖ|. For the first test 0 ≤ uₖ ≤ 1/4. Split at the rational number r = 0.182905. It satisfies sin²(π·211/1500) < r. Indeed y = 3.141593·211/1500 < 1 and the alternating sine series up through y⁹/9! gives an upper bound on sin y. [Prepare.py](Prepare.py) checks its square is below r. Here and below use the elementary bounds 3.14159 < π < 3.141593.

A coordinate in [r,1/4] certainly counts as a hit. Disregard all hits within [0,r], even the thin interval just below r where a hit is possible. Since β is positive this only strengthens the required lower bound. By symmetry we may sort the three coordinates. For j = 0,1,2,3, take 3−j low intervals followed by j high ones. On this product box verify

U = 0.9998 − G + β(108/103 − j) ≤ 0.

For the difference test, 0 ≤ uₖ ≤ 3/4 and arcsin(√uₖ) = π|tₖ|. Thus ∑ₖ arcsin²(√uₖ) ≥ π²/100 > 0.09869580. Put

aᵢ = 4ⁱ/(2 i² binom(2i,i)), Q(u) = ∑_{i=1}^{19} aᵢ uⁱ + (8/7) a₂₀ u²⁰.

The series for arcsin²(√u) has these coefficients aᵢ for i ≥ 1. To see this, y(z) = arcsin² z satisfies (1−z²)y″ − zy′ = 2, with y(0) = y′(0) = 0. Its even Taylor series has a₁ = 1 and ratio aᵢ₊₁/aᵢ = 2i²/((i+1)(2i+1)) < 1. The series converges for |z| < 1 and gives the same solution there. For u ≤ 1/8 the tail from i = 20 is bounded by a₂₀ u²⁰/(1−1/8). If any uₖ ≥ 1/8, the linear term alone gives Q(uₖ) ≥ uₖ > 0.09869580. In both cases every required difference satisfies

V = Q(u₁) + Q(u₂) + Q(u₃) − 0.09869580 ≥ 0.

The final test verifies **U = F − 0.001 ≤ 0 wherever V ≥ 0** in the entire product [0,3/4]³.

## Exact finite verification

Set K = 20. A degree K Bernstein basis on [0,1] consists of Bⱼ(u) = binom(K,j) uʲ(1−u)^(K−j). The basis is nonnegative and sums to one. Tensor products inherit these properties. An upper bound on each coefficient therefore gives an upper bound at every point.

For an integer frequency n from 0 to K, taking the real part of (cos πt + i sin πt)^(2n) gives

cos(2πnt) = ∑_{a=0}ⁿ (−1)ᵃ binom(2n,2a) uᵃ(1−u)^(n−a).

Multiply each summand by (u + 1−u)^(K−n) and divide each resulting coefficient by binom(K,j) to obtain the degree K coefficients. The coefficient of uⁱ in the sense of its degree K Bernstein representation at index j is binom(j,i)/binom(K,i).

To restrict any basis coefficient array to [l,h], [Prepare.py](Prepare.py) uses the following weights. The coefficient at new index j is the weighted mean of the old coefficients indexed by the total number of successes in K independent trials. Of these, j have success probability h and K−j have probability l. Indeed, if the choice of h over l in each trial has probability v, the overall success probability is l+(h−l)v and the number of trials using h has weights Bⱼ(v). Expanding gives exactly the restriction matrix in **split**.

The verifier checks the rows against [Upper102.lean](Upper102.lean), includes all six permutations, forms exact rational coefficients and clears denominators before tensor products. Each of the 5·21³ entries of U and 21 entries of Q is rounded upward to units of 10⁻⁸. The constant in V is exact at this scale. The signed 64-bit arrays go directly to [Bernstein.cpp](Bernstein.cpp) on the same host.

At each node, terminate successfully if all U upper coefficients are nonpositive. For the difference test there is an additional sufficient test. With M = 65536 seek an integer p ≥ 0 for which all coefficients of M U + p V are nonpositive. On V ≥ 0 this implies U ≤ 0. For each upper coefficient Uᵢ > 0 we require Vᵢ < 0 and take the maximum of ceil(M Uᵢ/(−Vᵢ)) as p. For the remaining coefficients only Vᵢ > 0 can violate the condition, and each such coefficient is tested.

Otherwise subdivide every interval at its midpoint. The left child coefficient j is the sum of the first j+1 coefficients with weights binom(j,i)/2ʲ, and the right child uses reversed indices and reversed output order. Round upwards after each axis. Nonnegative weights summing to one preserve the upper bounds. The axes are processed last to first by cyclic transposition.

The exact polynomials and domains permit sorting coordinates before subdivision. Correctness does not require the rounded arrays to remain symmetric. Start an axis index at 0 for a low interval, 1 for a high interval, and 0 in the difference test. Each bisection replaces the index by twice its value plus the child bit. Retaining nondecreasing triples covers all sorted points because equal intervals have the same boundaries and low intervals precede high ones. Endpoints may be assigned consistently to either covered child. The depth cap throws an error on any unresolved box.

Every loaded coefficient is checked to have absolute value at most floor((2⁶³−1)/2²⁰) = 2⁴³−1. Each midpoint weighted numerator, including intermediate partial sums, fits in signed 64 bits, since the positive unscaled weights sum to at most 2²⁰. Rounded coefficients retain the bound. The three-term V expression fits, M U is below 2⁵⁹ in magnitude, and p is below 2⁵⁹. The possible signed product p V is below 2¹⁰⁴ in magnitude and evaluated in signed 128 bits. C++ division by a positive integer truncates toward zero, so adding one exactly when the remainder is positive implements ceiling.

[Verification.txt](Verification.txt) records 27, 21, 13 and 1 cells for the four layer tests and 50,971 for the difference test. An independent reviewer rebuilt all 46,326 initial coefficients using a Chebyshev recurrence, matched them exactly, and reproduced the same subdivision counts with a separate integer Python implementation. That cross-check is additional evidence. The supplied checker pair is sufficient to replay the proof.
