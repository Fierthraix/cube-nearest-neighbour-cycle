# CubeCycle

A certified construction of 87 points for the cyclic nearest-neighbour challenge in the unit cube, with exact edge length 3/10. This exceeds the question author's reported 64 but does not claim optimality. The original unconstrained packing seed is credited to Huang and Yu via Packomania. Source: https://math.stackexchange.com/q/5155938.

Audited theorem declarations are listed in Audit.lean and Axioms.txt, from the original successful local audit. This is an unchanged dependency-closed selection. The portable Lake wrapper pins Lean 4.36.0 and the original dependencies; the extracted proof modules were rebuilt and their listed axioms rechecked directly with the pinned compiler and existing compiled dependencies; fresh Lake dependency installation is not claimed. Run lake build and lake env lean Audit.lean. See [Proof.md](Proof.md) for the mathematical explanation. Sources credited; AI-assisted; priority and external review are not established.

## Follow-up: upper bound and cycle-specific method limitation

- [Bound102](Bound102/README.md): the interval is now 87–102 for the strict nearest-neighbour cycle (88–102 for ordinary packings). The upper bound has a computer-assisted proof: Lean checks the exact deduction conditional on three hypotheses, separately verified by reproducible integer/rational certificate checks. No external code is used as a Lean proof rule. The fully formal 88-point seed obstruction applies only to that particular packing.
- [Contact](Contact/README.md): a verified fractional witness shows that the specified two-population Fourier relaxation with all 900 nonzero frequency triples up to radius 20 remains feasible at 102. It is not an actual point construction and does not improve the bound. Lean checks supporting lemmas; the rational and interval calculations are external.

Both extensions use the pinned Lean/Mathlib versions in the original project. For replay in a prepared pinned environment, run each subdirectory's verify.sh using the environment variable described in Bound102/README.md. For a standalone Mathlib setup, follow the listed module order. All research is AI-assisted; external peer review and historical priority have not been established.
