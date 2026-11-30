# Research notes from MathOverflow

These nine notes grew out of problems I found exceedingly interesting on MathOverflow. Some answers there fit in a few paragraphs. A paper leaves room to ask why a construction works, to draw the graph, or to return to a character sum and work out its value. I have linked each note to the answer it grew from. The papers credit the people who posed the questions and the arguments on which the answers depend.

Sergiu Alexandru Bîsceanu · [@SergiuBisceanu](https://github.com/SergiuBisceanu) · [MathOverflow profile](https://mathoverflow.net/users/470548/sergiu-alexandru-b%c3%aesceanu)

[Read the nine papers in one PDF](mo-research-notes.pdf)

| Paper | Result | Original answer | Lean certificate |
|---|---|---|---|
| [Two positive oscillatory integrals](papers/oscillatory-integrals/paper.pdf) | The two oscillatory quadrature integrals have the conjectured signs. | [MathOverflow](https://mathoverflow.net/a/515313) | [oscillatory_integrals](MOResearchNotes/OscillatoryIntegrals.lean) |
| [The square factor in a bordered Legendre determinant](papers/bordered-legendre-determinant/paper.pdf) | A single positive square factor works for every quadratic nonresidue. | [MathOverflow](https://mathoverflow.net/a/515718) | [sun](MOResearchNotes/SunConjecture.lean) |
| [A Hamming obstruction to a permutation equation](papers/permutation-equation/paper.pdf) | Thom’s equation misses at least one ninth of the letters in an infinite family. | [MathOverflow](https://mathoverflow.net/a/514994) | [symmetric_group_counterexample](MOResearchNotes/PermutationEquation.lean) |
| [Extremal bases and the vertices of a cube](papers/extremal-bases/paper.pdf) | Every basis of the cube is extremal from dimension three on. | [MathOverflow](https://mathoverflow.net/a/515305) | [classification](MOResearchNotes/ExtremalBases.lean) |
| [Four fixed points in a digital image](papers/digital-fixed-points/paper.pdf) | The five-cycle is the only digital image on more than four vertices for which four fixed points are impossible. | [MathOverflow](https://mathoverflow.net/a/509090) | [classification](MOResearchNotes/DigitalFixedPoints.lean) |
| [A planar graph whose square loses the fixed vertex property](papers/planar-graph-square/paper.pdf) | A nine-vertex planar graph has the fixed vertex property. Its categorical square loses it. | [MathOverflow](https://mathoverflow.net/a/515432) | [counterexample](MOResearchNotes/PlanarGraphSquare.lean) |
| [Diagonal intersections in a polygon on the integer parabola](papers/parabola-intersections/paper.pdf) | The integer parabola has asymptotically one distinct crossing for every four vertices. | [MathOverflow](https://mathoverflow.net/a/516751) | [intersection_asymptotic](MOResearchNotes/ParabolaAsymptotic.lean) |
| [Even counts of rooted trees in checkerboard plane graphs](papers/rooted-tree-parity/paper.pdf) | Four black triangles already give an even tree count. Each additional block triples it. | [MathOverflow](https://mathoverflow.net/a/514343) | [family_counts](MOResearchNotes/CheckerboardEmbedding.lean) |
| [The first variation of a turning cyclic polygon](papers/turning-cyclic-polygon/paper.pdf) | The area gained per radian is a quarter of the sum of the squared side lengths. | [MathOverflow](https://mathoverflow.net/a/518260) | [first_variation](MOResearchNotes/TurningHull.lean) |

## Checking the proofs

The project pins Lean and mathlib to 4.24.0. With [Elan](https://lean-lang.org/install/) installed, run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The first command downloads mathlib’s compiled library. The second builds the proofs for all nine papers. The last lists the axioms used by 31 named results and fails if any of them needs an axiom beyond the three standard ones. The [theorem guide](THEOREMS.md) records the exact statements and points to the supporting files.

Each paper has its own LaTeX source next to its PDF. To typeset the collection locally, run `make papers` with Tectonic installed. To rebuild the combined reader as well, install the Python packages `pypdf` and `reportlab` and run `make collection`.
