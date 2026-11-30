# Research notes from MathOverflow

Every so often I come across a problem on MathOverflow that I keep thinking about after I’ve posted an answer. These papers grew out of those questions. Sometimes what drew me back was a graph small enough to draw by hand, or a character sum that explained the square factor in a determinant. Each paper links back to the original discussion and credits the people whose ideas helped settle the question.

Sergiu Alexandru Bîsceanu · [@SergiuBisceanu](https://github.com/SergiuBisceanu) · [MathOverflow profile](https://mathoverflow.net/users/470548/sergiu-alexandru-b%c3%aesceanu)

| Paper | Result | Discussion and proof |
|---|---|---|
| [Two positive oscillatory integrals](papers/oscillatory-integrals/paper.pdf) | A comparison of polynomials with half-integer roots settles both sign conjectures for oscillatory quadrature. | [MO answer](https://mathoverflow.net/a/515313) · [Lean](MOResearchNotes/OscillatoryIntegrals.lean) |
| [The square factor in a bordered Legendre determinant](papers/bordered-legendre-determinant/paper.pdf) | A single positive square factor works for every quadratic nonresidue. | [MO answer](https://mathoverflow.net/a/515718) · [Lean](MOResearchNotes/SunConjecture.lean) |
| [A Hamming obstruction to a permutation equation](papers/permutation-equation/paper.pdf) | Thom’s equation misses at least one ninth of the letters in an infinite family. | [MO answer](https://mathoverflow.net/a/514994) · [Lean](MOResearchNotes/PermutationEquation.lean) |
| [Extremal bases and the vertices of a cube](papers/extremal-bases/paper.pdf) | Every basis of the cube is extremal from dimension three on. | [MO answer](https://mathoverflow.net/a/515305) · [Lean](MOResearchNotes/ExtremalBases.lean) |
| [Four fixed points in a digital image](papers/digital-fixed-points/paper.pdf) | The five-cycle is the only digital image on more than four vertices for which four fixed points are impossible. | [MO answer](https://mathoverflow.net/a/509090) · [Lean](MOResearchNotes/DigitalFixedPoints.lean) |
| [A planar graph whose square loses the fixed vertex property](papers/planar-graph-square/paper.pdf) | Every endomorphism of an explicit planar graph fixes a vertex. Its categorical square admits one that moves every vertex. | [MO answer](https://mathoverflow.net/a/515432) · [Lean](MOResearchNotes/PlanarGraphSquare.lean) |
| [Diagonal intersections in a polygon on the integer parabola](papers/parabola-intersections/paper.pdf) | The integer parabola has asymptotically one distinct crossing for every four vertices. | [MO answer](https://mathoverflow.net/a/516751) · [Lean](MOResearchNotes/ParabolaAsymptotic.lean) |
| [Even counts of rooted trees in checkerboard plane graphs](papers/rooted-tree-parity/paper.pdf) | A checkerboard plane graph with four black triangles has 16 rooted trees. Gluing on another block triples the count. | [MO answer](https://mathoverflow.net/a/514343) · [Lean](MOResearchNotes/CheckerboardEmbedding.lean) |
| [The first variation of a turning cyclic polygon](papers/turning-cyclic-polygon/paper.pdf) | The area gained per radian is a quarter of the sum of the squared side lengths. | [MO answer](https://mathoverflow.net/a/518260) · [Lean](MOResearchNotes/TurningHull.lean) |

## Checking the proofs

The project pins Lean and mathlib to 4.24.0. With [Elan](https://lean-lang.org/install/) installed, run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The first command downloads mathlib’s compiled library. The second builds the proofs. The last prints the axioms used by each audited theorem and fails if any proof uses an axiom outside Lean’s three standard ones. The exact statements and their supporting files are in the [theorem guide](THEOREMS.md).

Each paper has its LaTeX source beside its PDF. With Tectonic installed, `make papers` typesets any papers whose sources have changed.
