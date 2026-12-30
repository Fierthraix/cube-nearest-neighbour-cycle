# CubeCycle

A certified construction of 87 points for the cyclic nearest-neighbour challenge in the unit cube, with exact edge length 3/10. This exceeds the question author's reported 64 but does not claim optimality. The original unconstrained packing seed is credited to Huang and Yu via Packomania. Source: https://math.stackexchange.com/q/5155938.

Audited theorem declarations are listed in Audit.lean and Axioms.txt, from the original successful local audit. This is an unchanged dependency-closed selection. The portable Lake wrapper pins Lean 4.36.0 and the original dependencies; the extracted proof modules were rebuilt and their listed axioms rechecked directly with the pinned compiler and existing compiled dependencies; fresh Lake dependency installation is not claimed. Run lake build and lake env lean Audit.lean. See [Proof.md](Proof.md) for the mathematical explanation. Sources credited; AI-assisted; priority and external review are not established.
