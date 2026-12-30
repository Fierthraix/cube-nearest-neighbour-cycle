# What the 88-point packing permits

The [Packomania cube table](https://www.packomania.com/scu/scu.html) lists an 88-sphere arrangement at point spacing 0.300462606289, attributed in that table to reference [31]. Normalizing its centre coordinates to span [0,1] gives the checkerboard below, up to rounding of the source decimals. The proof uses an exact formula.

Take

S = {(i/4,j/6,k/4) | 0 ≤ i,k ≤ 4, 0 ≤ j ≤ 6, i+j+k even}

with integer indices. There are 52 sites with j even and 36 with j odd. If j differs by at least two, the distance is at least 1/3. In a common layer the checkerboard constraint gives distance at least √2/4. For a difference of one layer, the least possible distance is √(1/16+1/36) = √13/12 > 3/10. Each even-layer site has at least two such closest sites. Choose an adjacent odd layer and step one grid unit inward along either the first or third axis. This also works at corners.

Thus 88 is a valid lower bound for the **ordinary packing** problem. Every shortest edge joins different parities. A directed tour must have at least 16 arcs from an even layer to an even layer, because at most 36 of the 52 even-layer successors can be in odd layers. This is incompatible with the two closest neighbours requirement.

## Quantitative obstruction in Lean

[Seed88.lean](Seed88.lean) labels the even-layer sites 0 through 51 and the other sites 52 through 87. For m in 0 through 24, (m mod 5, floor(m/5)) runs through the possible first and third integer coordinates. Its parity agrees with their sum. The code takes m even on the first group of layers and odd on the second. The integer certificate **cert** checks every pair within the first group and two explicit witnesses per site. The actual coordinates are the integer triples **raw** divided by 12.

Let q be any placement of the labels and let δ be the greatest Euclidean displacement from these seed positions. A tour has an injective successor map s without fixed points and a predecessor map p. Only the following necessary nearest-neighbour condition is imposed. At each label i the successor must be no farther than any other label except i and the predecessor. This permits ties, and even permits arbitrary p.

Take an even-layer label i whose successor was also in an even layer. Such a label exists by **forced**. Its successor is now at distance at least 1/3 − 2δ. Of the two original odd-layer witnesses at least one is different from p(i), hence gives an allowed competitor. Its new distance is at most √13/12 + 2δ. Consequently

**δ ≥ (4−√13)/48 ≈ 0.00821768** by **Seed88.must_move**.

If all cycle edges are required to have length exactly 0.3, the successor alone forces

**δ ≥ (1/3−3/10)/2 = 1/60** by **Seed88.fixed_length**.

The placement may even leave the cube. There is no reliance on a numerical approximation, a planar theorem or an external certificate for these two Lean conclusions. A different 88-point arrangement could evade both local obstructions.

## Numerical experiment

[Explore88.py](Explore88.py) generates the exact seed formula in floating point. It selects near tours by mixed-integer optimization, removes subtours and runs bounded optimization of positions. It seeks adjacent distances 0.30015 with other distances at least 0.30030, then rounds to a millionth for final comparison. These search targets would allow unequal edge lengths after rounding. The objective uses only initially nearby pairs, while the final check inspects all pairs. The six trials in [Exploration.txt](Exploration.txt) all failed. The five fields are the size, objective, least and greatest squared cycle-edge lengths and the least squared nonedge length. Squared lengths are in units of 10⁻¹². In each trial the least edge fell below the required 90,000,000,000 units.

This bounded search neither establishes nonexistence nor adds to the lower bound. It uses NumPy 1.26.4 and SciPy 1.11.4 with a fixed random seed. Solver versions and time limits may affect the search. The proof replay does not run this file.
