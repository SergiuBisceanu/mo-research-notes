# The formal statements

Each heading below names a paper. Lean declarations have the prefix `MOResearchNotes`, followed by the name of their module. The [audit](Audit.lean) lists the fully qualified names and reports their axiom dependencies when run.

### Two positive oscillatory integrals

`oscillatory_integrals` states the sine and cosine conjectures on the original interval $[-1,1]$, with the floor in $N$, the two conditions on $\sin(2\xi)$ and the sign of $\sin\xi$. The certificate proves the endpoint integral identity, the half-integer root comparison, positivity on the remaining interval, and the change of variables. [Proof](MOResearchNotes/OscillatoryIntegrals.lean)

### The square factor in a bordered Legendre determinant

`sun` states that if $p=4m+1=x^2+4y^2$ is prime and $y>0$, there is one positive integer $t$, divisible by $m$, such that $|T(d,p)|=2^{2m}yt^2$ for every quadratic nonresidue $d$. Here $T$ is the determinant of the actual integer matrix including its border. The proof constructs the column permutation, diagonalizes the circulant, proves Galois descent for the product over inverse pairs, evaluates the exceptional Jacobi sum, and verifies nonvanishing modulo $p$. [Main theorem](MOResearchNotes/SunConjecture.lean) · [Spectrum](MOResearchNotes/SunSpectrum.lean) · [Integer square](MOResearchNotes/BorderedLegendreDeterminant.lean) · [Jacobi sum](MOResearchNotes/Jacobsthal.lean) · [Nonvanishing](MOResearchNotes/SunNonvanishing.lean)

### A Hamming obstruction to a permutation equation

`symmetric_group_counterexample` gives the conjugate involutions on a set of $3k$ letters and proves $3k\leq 9d(x^2\sigma,\tau x)$ for every permutation $x$. The metric counts individual disagreements. [Proof](MOResearchNotes/PermutationEquation.lean)

### Extremal bases and the vertices of a cube

`classification` gives the dimension criterion for the existence of a non-extremal basis. `witness_count` applies to an arbitrary family of directions. `sharp_witness_count` exhibits bases attaining the bound. The formal basis and norm are those of the real coordinate space with its sup norm. [Proof](MOResearchNotes/ExtremalBases.lean)

### Four fixed points in a digital image

`classification` says that a simple graph with at least five vertices fails to admit a digitally continuous self-map with exactly four fixed points if and only if it is isomorphic to the five-cycle. An edge may collapse to one vertex. The statement includes disconnected and infinite graphs. [Proof](MOResearchNotes/DigitalFixedPoints.lean)

### A planar graph whose square loses the fixed vertex property

`counterexample` proves that every endomorphism of the specified graph fixes a vertex and that a fixed-point-free endomorphism exists on its categorical square. `diameter_at_most_two` certifies connectivity. The integral drawing is checked over real segments, including the intersections of incident edges. Here every edge maps to an edge with distinct endpoints. [Proof and drawing](MOResearchNotes/PlanarGraphSquare.lean)

### Diagonal intersections in a polygon on the integer parabola

`actual_crossings` identifies the finite set being counted with intersections of distinct real open chords. `intersection_asymptotic` proves $I(n)\sim n^4/24$ by an elementary argument. Its quantitative version, `elementary_power_saving`, bounds the deficit by $O(n^{95/24})$. `logarithmic_lower` gives the lower bound $\Omega(n^3\log n)$. The finer upper bound $O(n^3(\log n)^5)$ in `actual_error` invokes de la Bretèche’s Corollary 1.4 as the explicit hypothesis `BretecheEstimate`, whose definition specifies the finite set of arithmetic sextuples. [Real crossings and finer estimate](MOResearchNotes/ParabolaIncidence.lean) · [Leading term](MOResearchNotes/ParabolaAsymptotic.lean) · [Elementary power saving](MOResearchNotes/ParabolaPowerSaving.lean) · [Lower bound](MOResearchNotes/ParabolaDefectLower.lean) · [Published arithmetic input](https://doi.org/10.1112/plms/pdm001)

### Even counts of rooted trees in checkerboard plane graphs

`family_counts` gives the numbers of vertices, edges, black triangles and outward trees for all $k$. The final count is $16\cdot3^k$. Each tree is a choice of parents in the constructed graph with every parent chain ending at the root. The rotation system identifies the cycles bounding the black and white faces, checks connectivity, and has Euler characteristic two. The usual realization of a connected oriented rotation system then gives a sphere. The paper describes the planar realization by gluing at a root. [Trees](MOResearchNotes/RootedTreeParity.lean) · [Embedding](MOResearchNotes/CheckerboardEmbedding.lean)

### The first variation of a turning cyclic polygon

`hull_area` sorts the original and rotated angular vertex lists and calculates the shoelace area through the first crossing. `first_variation` gives its right derivative from the squared Cartesian side lengths. For closed angular sets, the paper identifies the hull area with an arclength integral by removing the complementary circular segments. Starting from this representation, `compact_expansion` proves the second-order formula for the turned set, including the contribution carried by its angular measure. The companion module constructs the complementary gaps and proves the quarter-squared-chord derivative for closed vertex sets, including the countable case. [Finite polygon](MOResearchNotes/TurningHull.lean) · [Convex hull support lines](MOResearchNotes/CircleSupport.lean) · [Compact angular sets](MOResearchNotes/CompactTurningHull.lean) · [Canonical gaps and chords](MOResearchNotes/TurningGapLengths.lean)
