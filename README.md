# Research notes from MathOverflow

Every so often I come across a problem on MathOverflow that I keep thinking about after I’ve posted an answer. These papers grew out of those questions. Sometimes what drew me back was a graph small enough to draw by hand, or a character sum that explained the square factor in a determinant. Each paper links back to the original discussion and credits the people whose ideas helped settle the question.

In the paper on Thom’s equation, a pair of involutions led to a criterion for exact solvability. For many independent rotations of a cyclic polygon, the leading term of the mean area deficit depends only on the radius and the number of vertices. In Gauss’s table it pays to leave a fraction unreduced. The numerator 58 reappears as the next denominator.

Sergiu Alexandru Bîsceanu · [@SergiuBisceanu](https://github.com/SergiuBisceanu) · [MathOverflow profile](https://mathoverflow.net/users/470548/sergiu-alexandru-b%c3%aesceanu)

| Paper | Result | Discussion and proof |
|---|---|---|
| [Brownian exit probabilities and the Riemann mapping theorem](papers/brownian-geometry/paper.pdf) | One boundary arc gives both strip coordinates. Its exit probability gives the horizontal coordinate, and a signed crossing count gives differences of height. | [MO question](https://mathoverflow.net/questions/515949) · [Lean by page](papers/brownian-geometry/PROOFS.md) |
| [Gauss’s cubic units and a lattice sum](papers/gauss-cubic-units/paper.pdf) | A substitution runs through Gauss’s table of units in both directions. The lattice sum recovers its fourth row. Cyclic averaging reduces the sharp limiting error constant from $12$ to $2\sqrt{3}$. | [MO answer](https://mathoverflow.net/a/506658) · [Lean by statement](papers/gauss-cubic-units/PROOFS.md) · [Manuscripts](papers/gauss-cubic-units/SOURCES.md) · [Lattice plate](papers/gauss-cubic-units/lattice.pdf) |
| [Two positive oscillatory integrals](papers/oscillatory-integrals/paper.pdf) | A comparison of polynomials with half-integer roots settles both sign conjectures. Moving the roots by a fixed total distance gives a sharp lower bound. | [MO answer](https://mathoverflow.net/a/515313) · [Lean](MOResearchNotes/OscillatoryIntegrals.lean) |
| [The square factor in a bordered Legendre determinant](papers/bordered-legendre-determinant/paper.pdf) | A single square factor works for every quadratic nonresidue. A binomial residue determines the sign of the determinant. | [MO answer](https://mathoverflow.net/a/515718) · [Lean](MOResearchNotes/SunConjecture.lean) |
| [A Hamming obstruction to a permutation equation](papers/permutation-equation/paper.pdf) | On $3k$ letters, our conjugate involutions force exactly $k$ errors at the optimum for every $k\ge2$. The cycles of the product decide exact solvability for any two involutions. | [MO answer](https://mathoverflow.net/a/514994) · [Lean](MOResearchNotes/PermutationEquation.lean) |
| [Extremal bases and the vertices of a cube](papers/extremal-bases/paper.pdf) | Every basis of the cube is extremal from dimension three on. We determine exactly which sets of corners its lines can reach. | [MO answer](https://mathoverflow.net/a/515305) · [Lean](MOResearchNotes/ExtremalBases.lean) |
| [Four fixed points in a digital image](papers/digital-fixed-points/paper.pdf) | Every digital image on more than four vertices except the five-cycle retracts onto four vertices. On a labelled cycle we count maps for every fixed-set size. | [MO answer](https://mathoverflow.net/a/509090) · [Lean](MOResearchNotes/DigitalFixedPoints.lean) |
| [A planar graph whose square loses the fixed vertex property](papers/planar-graph-square/paper.pdf) | Every endomorphism of the graph fixes a vertex. In its square and all higher powers, the automorphisms share a fixed vertex and some endomorphisms move every vertex. | [MO answer](https://mathoverflow.net/a/515432) · [Lean](MOResearchNotes/PlanarGraphSquare.lean) |
| [Diagonal intersections in a polygon on the integer parabola](papers/parabola-intersections/paper.pdf) | An elementary argument bounds the crossing deficit by $O_\varepsilon(n^{23/6+\varepsilon})$. Counting the repetitions on rational vertical lines sharpens the lower bound for the deficit. | [MO answer](https://mathoverflow.net/a/516751) · [Lean](MOResearchNotes/ParabolaAsymptotic.lean) |
| [Even counts of rooted trees in checkerboard plane graphs](papers/rooted-tree-parity/paper.pdf) | The smallest member has 16 rooted trees. Each new block triples the count and adds a cyclic factor of order three to the Laplacian cokernel. | [MO answer](https://mathoverflow.net/a/514343) · [Lean](MOResearchNotes/CheckerboardEmbedding.lean) |
| [The first variation of a turning cyclic polygon](papers/turning-cyclic-polygon/paper.pdf) | The area initially gained per radian is $\frac{1}{4}\sum_j s_j^2$, where the $s_j$ are the side lengths. Under many independent rotations, the mean deficit has the same expansion for every polygon with the same number of vertices. | [MO answer](https://mathoverflow.net/a/518260) · [Lean](MOResearchNotes/TurningHull.lean) |
| [Pairwise products of four integers and an ideal tetrahedron](papers/six-products/paper.pdf) | The ordered positive count is a divisor sum with a Hurwitz class-number correction. Its summatory count has a second term from the tetrahedron’s faces. Every integer above 55 is represented. | [MO question](https://mathoverflow.net/q/402230) · [Lean](THEOREMS.md#pairwise-products-of-four-integers-and-an-ideal-tetrahedron) · [Python](checks/six_products.py) |
| [Short presentations, large finite groups and busy beavers](papers/short-groups/paper.pdf) | The largest finite group order on $n$ relator letters grows like the two-symbol busy beaver function up to constant factors in the state budget. Finiteness remains undecidable for residually finite 2-groups with property (T) and a uniform word algorithm. | [MO question](https://mathoverflow.net/q/480631) · [Lean proofs](THEOREMS.md#short-presentations-large-finite-groups-and-busy-beavers) · [Proof sketch](papers/short-groups/sketch.md) |

## Checking the proofs

The project pins Lean and mathlib to 4.24.0. With [Elan](https://lean-lang.org/install/) installed, run the following commands at the repository root.

~~~sh
lake exe cache get
make audit
~~~

The first command downloads mathlib’s compiled library. The second builds the proofs and checks their axiom dependencies. The [theorem guide](THEOREMS.md) gives the statements, their hypotheses and the parts of each proof covered by Lean.

For the Brownian proof, `make replay-brownian-geometry` builds its library, audits the proof and replays its declarations in the Lean kernel starting from mathlib. The corresponding commands for Gauss’s cubic units and short group presentations are `make replay-gauss` and `make replay-short-groups`.

Each paper has its LaTeX source beside its PDF. With Tectonic installed, `make papers` typesets papers whose sources have changed. The [prose guide](PROSE.md) gives examples from the Gauss note.

For the bordered determinant, `python3 checks/sun_trace.py` compares the signed resultants with direct determinants through $p=401$. For the six-products paper, `python3 checks/six_products.py 3000` reproduces the numerical checks using the Python standard library.

The Lean certificates are produced by LLMs.
