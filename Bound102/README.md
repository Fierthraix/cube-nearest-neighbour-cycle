# Unit cube with minimum distance 3/10

**Upper bound 102 for arbitrary packings.** The [published Lean construction](https://github.com/Fierthraix/cube-nearest-neighbour-cycle) supplies 87 cyclic points. For [Tulleken's problem](https://math.stackexchange.com/q/5155938) the resulting range is **87 ≤ N ≤ 102**. The range for ordinary point packings is **88 through 102**. The exact optimum in either setting remains unresolved here.

This research round improves the previous local upper bound of 105. The new estimate combines a finite Fourier inequality with a count in six shallow layers. A putative 102-point packing must have at least 101 incidences in the six layers of width 0.078, counting points near several faces several times. The proof uses a longer Fourier period than the earlier local certificate, allowing finer frequency spacing. Numerical linear programming with sampled constraints and refinement near extrema was used to find weights. The proof starts from their integer values.

| File | Scope |
|---|---|
| [Proof.md](Proof.md) | Fourier argument, analytic reduction, exact arithmetic and subdivision |
| [Planar.md](Planar.md) | Separate 19-point square exclusion and its sources |
| [Upper102.lean](Upper102.lean) | Exact mass, conditional upper bound and necessary face count |
| [Layers.lean](Layers.lean) | Projection, layer count, Fourier summation and numerical contradiction |
| [Seed.md](Seed.md) and [Seed88.lean](Seed88.lean) | Fully formal local obstruction for the 88-point checkerboard |
| [Verification.txt](Verification.txt) | Successful replay with 17 axiom checks |
| [Explore88.py](Explore88.py) and [Exploration.txt](Exploration.txt) | Optional six-trial numerical search, unsuccessful |

## Verification boundary

**BoxLP.Layers.upper102** takes three explicit hypotheses. The planar statement **Square19** is checked separately by [Square19.cpp](Square19.cpp). The trigonometric statements **LayerTest** and **UpperTest** are reduced in [Proof.md](Proof.md) to five polynomial tests certified with [Prepare.py](Prepare.py), [Layers.csv](Layers.csv) and [Bernstein.cpp](Bernstein.cpp). Lean checks the implication, including the Euclidean scaling, projection, Fourier identity and exact mass. This is a computer-assisted proof with external checks. No external program is used as a Lean proof rule.

The proof of **Seed88.must_move** and **Seed88.fixed_length** has no such external inputs. The checkerboard obstruction is local. No proof that all 88-point cycles are impossible is claimed.

Two independent reviewers checked the 102 argument. One reconstructed the coefficients and reproduced all polynomial cell counts using a separate integer implementation. Both obtained the planar exclusion, one by a separate symmetry reduction and the other by full enumeration. The code for these independent reviews is outside the replay. Their checks supplement the supplied reproducible source. The final Lean replay includes the additional occupancy implication and seed obstruction.

## Replay

From this directory on Ubuntu run

```bash
bash verify.sh
```

The script uses Lean 4.36.0 with two threads, the pinned Lean Pool checkout fe4ae180880786344abaeff253be34ce33a7915b and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Set GEOMETRY_LEAN_ROOT to your prepared pinned Lean environment. The root must contain pool, the existing leanpath text file and the elan/toolchains installation as in [lean.sh](lean.sh). On another machine with an equivalent Mathlib setup, compile Fourier, FourierBound, Layers, Upper102 and Seed88 in that order and run Audit.lean. Build products go under work/. Only Mathlib imports are required. Use the relative order in verify.sh.

The external checks can also be replayed independently with Python 3, NumPy and GNU C++17 supporting signed 128-bit integers. The recorded environment used Python 3.12.3, NumPy 1.26.4 and g++ 13.3.0. Keep assertions enabled. Run all commands from the same directory and use a single host for the binary data.

```bash
mkdir -p work
g++ -std=c++17 -O3 Square19.cpp -o work/square
work/square
g++ -std=c++17 -O3 Bernstein.cpp -o work/check
OPENBLAS_NUM_THREADS=1 python3 Prepare.py > work/tensors.bin
work/check < work/tensors.bin
```

The 88-point seed comes from the [Packomania cube table](https://www.packomania.com/scu/scu.html). The search also covered the source question, the published 87-point project, related cube-packing and upper-bound literature, the local Lean Pool inventory and existing lane reservations. A best-known numerical packing by itself gives no upper bound. No priority or exhaustive literature claim is made. Research and verification remained local, with no changes to the earlier archive or published work.
