# Exact contacts and edge midpoints in the cube

## Result and limitation

For [Tulleken's question](https://math.stackexchange.com/q/5155938) the [87-point construction](https://github.com/Fierthraix/cube-nearest-neighbour-cycle) and the [102-point upper bound](../Bound102/README.md) stand. The present test uses the stronger requirements of two incident edges of length 3/10 at every vertex, with every other distance strictly larger. It does **not** prove existence of an 88-point cycle or exclude one.

**Obstruction.** Even with both vertex and edge-midpoint distributions, exact incident distances, strict separation for nonincidences, the six layer bounds, a second-moment identity and all 900 nonzero integer frequency triples of Euclidean norm at most 20 up to signed permutation, the relaxation specified below is feasible at N = 102. It includes every frequency used in the preceding bound. Consequently no choice of coefficients in this two-population Fourier relaxation alone can lower 102 to 101. This is a limitation of the method. The certificate is a set of fractional probability laws, not coordinates for 102 points.

## Constraints tested

Translate the cube to the origin and multiply positions by 10/3. Write xᵢ for vertices and yᵢ = (xᵢ+xᵢ₊₁)/2 for edge midpoints. Coordinates are in [−5/3,5/3], and a step has length one. The indices are cyclic. For a hypothetical tour take the following seven probability laws, always choosing uniformly among the indicated opportunities. Symmetrize each law by all signed coordinate permutations. Thus each atom in the data denotes its full orbit with uniform conditional weights.

| Law | Quantity | Required support |
|---|---|---|
| V | vertex xᵢ | cube |
| M | edge midpoint yᵢ | cube |
| E | oriented step xᵢ₊₁−xᵢ | length 1 |
| U | difference of distinct nonconsecutive vertices | length > 1 |
| B | difference of vertex and nonincident midpoint | squared length > 3/4 |
| J | difference of adjacent midpoints | length > 1/2 and ≤ 1 |
| W | difference of midpoints of disjoint edges | squared length > 1/2 |

All differences have absolute coordinates at most 10/3. The incident vertex-to-midpoint law is E/2. The two endpoints of each edge are counted with equal weights. The geometry follows from

|p−(a+b)/2|² = (|p−a|²+|p−b|²)/2 − |a−b|²/4.

For B, at most one endpoint can itself be consecutive with the outside vertex, so at least one distance exceeds one. Apply the identity twice for W, where at least one of the four endpoint distances exceeds one. For J the difference is half a two-step chord and the triangle inequality bounds the chord by two. These strict statements use N = 102. The weaker closed bounds and identities are formalized in [Midpoints.lean](Midpoints.lean).

Require also

**E_M |y|² = E_V |x|² − 1/4**,

by summing the same identity with p = 0. For each of the six faces impose expected count at most 18 at depth less than 0.26. This follows by projection as in the [previous proof](../Bound102/Planar.md). Equivalently by symmetry require N E_V h(x) ≤ 108 where h counts coordinates with |xₖ| > 211/150. The witness gives total layer mass 106.95145631068284. As a fractional distribution it need not give integral counts.

## Fourier matrices

For integer f = (a,b,c) with 0 ≤ a ≤ b ≤ c and a²+b²+c² ≤ 400, let φ_f(t) be the average over six permutations of the product

cos(πa t₁/5) cos(πb t₂/5) cos(πc t₃/5).

Averaging exp(iπ f·t/5) over all 48 signed permutations gives the same real number. This is the frequency convention of the 102 bound in the new scale. Write v,m,e,u,b,j,w for the means of φ_f under V,M,E,U,B,J,W, respectively, and h for the mean under E/2. These letters below are scalar moments for one fixed frequency.

The following matrix must be positive semidefinite for every f.

- P = 1 + 2e + (N−3)u − N v².
- D = 1 + 2j + (N−3)w − N m².
- C = 2h + (N−2)b − N vm.
- The diagonal entries are P and D, and both off-diagonal entries are C.

To derive it, for each signed permutation of f let X and Y be the sums of the corresponding complex exponentials over all vertices and all midpoints respectively. Their averages are Nv and Nm. The mean of |r(X−Nv)+s(Y−Nm)|² divided by N is r²P + 2rsC + s²D for arbitrary real r,s. Count ordered pairs by their type. For each vertex, there is one diagonal term, two consecutive vertices and N−3 other vertices. Each midpoint has two adjacent midpoints, and a vertex has two incident midpoints. This gives exactly the displayed coefficients. [Moments.lean](Moments.lean) proves the averaged square inequality for arbitrary arrays of phases.

The relaxation keeps these necessary conditions on the seven laws. It omits joint consistency across several labels. For instance, twice the adjacent-midpoint difference comes from a two-step vertex chord and is therefore a component of U in a genuine cycle. No inclusion of this submeasure is required here. It also omits cross-frequency correlations, integrality and conditions that would require recovering one ordering. The obstruction is confined to the stated relaxation.

## Exact certificate

[Atoms.csv](Atoms.csv) stores nonnegative coordinate numerators over 30,000,000,000 and positive mass numerators over 100,000,000,000,000. These are seven independent probability laws. Make just two adjustments to the tabulated coordinates.

1. Divide each E atom by its norm, giving exact unit steps.
2. Scale all M atoms by the same positive factor ρ, whose square is (E_V |x|² − 1/4) divided by the tabulated, unscaled midpoint second moment. This enforces the second-moment identity exactly.

[Check.py](Check.py) uses only standard Python rational and integer arithmetic. It verifies all masses, box and distance conditions and 1−10⁻⁹ < ρ ≤ 1 by squaring. For each E atom its tabulated radius differs from one by at most 3/(3·10¹⁰). Every adjusted midpoint stays inside the cube. [Modes.csv](Modes.csv) is checked against the entire sorted frequency range and the 297 rows of [Support102.csv](Support102.csv), a copy of the preceding certificate. The zero frequency gives P = D = C = 0 identically by the normalization of each law.

For the remaining 900 frequencies the main checker evaluates rational approximations at the tabulated coordinates before the two adjustments. Fold cosine arguments by exact evenness, periodicity and reflection into [0,π/2]. Use 3.14159265358979 in place of π. The code brackets π to 10⁻¹⁴ by Machin's formula π = 16 atan(1/5) − 4 atan(1/239) and alternating series bounds. The cosine polynomial up to degree 20 has error bounded by 2²²/22! < 10⁻¹⁴ in the folded interval. Rounding to a multiple of 10⁻¹⁰ and any subsequent sign reflection therefore give error below 2·10⁻¹⁰. All approximants have magnitude at most one, checked directly. Telescoping the three factors bounds each product error by 6·10⁻¹⁰.

A product of the three cosines has Euclidean gradient norm bounded by π‖f‖/5 ≤ 4π < 13. This bound survives the permutation average. Every tabulated midpoint has norm less than 3, so the adjustment changes a midpoint by less than 3·10⁻⁹. The step adjustment moves each step by at most 10⁻¹⁰, and moves its half by at most half as much. Each computed moment thus differs from its true value by at most 5·10⁻⁸. The entry error is bounded by

(102 + 2·102) · 5·10⁻⁸ < 16·10⁻⁶

using the bound one on all exact and computed means. [Moments.lean](Moments.lean) checks this propagation. Subtract 16·10⁻⁶ from each computed diagonal and add it to the computed absolute off-diagonal. The least resulting lower bounds, rounded down to millionths, are 933·10⁻⁶ for P, 17682·10⁻⁶ for D and 12·10⁻⁶ for PD−C². These imply strict positive definiteness for every tested nonzero frequency. The elementary implication to quadratic form positivity is also in Lean.

An independent calculation in [Crosscheck.py](Crosscheck.py) uses 42-digit mpmath intervals on the adjusted coordinates, initializes the cosine at the fundamental frequency and obtains higher multiples by the Chebyshev recurrence. It bounds each resulting cosine by an explicitly checked interval around a fixed-point approximation, then verifies the block inequalities using integer arithmetic. The rational checker alone suffices for the computational part.

## Reproducibility and scope

Run `python3 Check.py` in this directory. For the Lean audit, set GEOMETRY_LEAN_ROOT as described in [the upper-bound replay instructions](../Bound102/README.md). For the complete Lean audit plus both checks, run `bash verify.sh`. The latter uses the same pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Lean Pool fe4ae180880786344abaeff253be34ce33a7915b as [lean.sh](lean.sh). The independent interval calculation uses mpmath 1.2.1. The [recorded transcript](Verification.txt) covers eleven declarations with only the standard three axioms. The discrete certificate computation and the identification of the laws with cycle-pair counts are outside Lean.

The witness was found by numerical linear programming. First select the vertex and edge laws and a nonconsecutive gap law with positive margins P. Next fit a midpoint law and a cross-gap law while limiting |C|/√P and matching the midpoint second moment. Finally select the adjacent and disjoint midpoint gap laws to keep D above C²/P. The numerical search itself is unnecessary for verification.

The result is an obstruction to this route to improving 102, with no priority claim. No new bound for the actual maximum is inferred from fractional feasibility.
