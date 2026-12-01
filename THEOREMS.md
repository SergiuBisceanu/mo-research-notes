# The formal statements

The links below lead to the Lean statements behind each paper. The [original audit](Audit.lean) and [companion audit](FurtherAudit.lean) list the fully qualified declarations and check the axioms they use.

### Two positive oscillatory integrals

`oscillatory_integrals` states the sine and cosine conjectures on the original interval $[-1,1]$, with the floor in $N$, the two conditions on $\sin(2\xi)$ and the sign of $\sin\xi$. The certificate proves the endpoint integral identity, the half-integer root comparison, positivity on the remaining interval, and the change of variables. [Proof](MOResearchNotes/OscillatoryIntegrals.lean)

For a fixed total displacement of the roots, `endpoint_bound` gives the minimum of the signed endpoint functional. Moving only the last root attains it. From degree three onward, `equality_rigidity` shows that this is the only minimizing displacement. The bound also holds for every linear functional nonnegative on the lower Newton basis elements. [Displacement and equality](MOResearchNotes/OscillatoryStability.lean)

### The square factor in a bordered Legendre determinant

`sun` states that if $p=4m+1=x^2+4y^2$ is prime and $y>0$, there is one positive integer $t$, divisible by $m$, such that $|T(d,p)|=2^{2m}yt^2$ for every quadratic nonresidue $d$. Here $T$ is the determinant of the actual integer matrix including its border. The proof constructs the column permutation, diagonalizes the circulant, proves Galois descent for the product over inverse pairs, evaluates the exceptional Jacobi sum, and verifies nonvanishing modulo $p$. [Main theorem](MOResearchNotes/SunConjecture.lean) · [Spectrum](MOResearchNotes/SunSpectrum.lean) · [Integer square](MOResearchNotes/BorderedLegendreDeterminant.lean) · [Jacobi sum](MOResearchNotes/Jacobsthal.lean) · [Nonvanishing](MOResearchNotes/SunNonvanishing.lean)

`legendre_mode` evaluates each nonconstant Fourier mode modulo $p$ by a binomial coefficient. With $p=4m+1$ and $N=2m$, `all_signs` proves that the integer determinant has the sign of the least absolute residue of $N\binom{N}{m}d^m$ for every nonresidue $d$. The square factor also has a distinguished signed root once a primitive root is chosen. `root_residue` constructs that integer from the inverse pairs of modes and computes its residue modulo $p$. [Fourier modes](MOResearchNotes/SunBinomialModes.lean) · [Sign](MOResearchNotes/SunUniformSign.lean) · [Signed root](MOResearchNotes/SunRootResidue.lean)

### A Hamming obstruction to a permutation equation

`symmetric_group_counterexample` gives the conjugate involutions on a set of $3k$ letters and proves $3k\leq 9d(x^2\sigma,\tau x)$ for every permutation $x$. The metric counts individual disagreements. [Proof](MOResearchNotes/PermutationEquation.lean)

For two involutions on any finite set, `ExactPermutationEquation.classification` settles exact solvability. At each cycle length divisible by three, the number of exchanged pairs of product cycles must equal the number of individually preserved cycles plus a nonnegative multiple of three. The proof constructs a reversible cube root whenever the condition holds. [Criterion](MOResearchNotes/ExactPermutationEquation.lean) · [Interlacing](MOResearchNotes/ReversibleCubeRoots.lean)

### Extremal bases and the vertices of a cube

`classification` gives the dimension criterion for the existence of a non-extremal basis. `witness_count` applies to an arbitrary family of directions. `sharp_witness_count` exhibits bases attaining the bound. The formal basis and norm are those of the real coordinate space with its sup norm. [Proof](MOResearchNotes/ExtremalBases.lean)

`nearby_prescribed_basis` realizes any prescribed union of at most $n$ antipodal corner pairs by bases arbitrarily close to the coordinate basis, for $n\ge2$. For the relative interiors of codimension-two faces, `ridge_capacity` gives the exact threshold for $r+1$ directions, namely $n\le 2^r$. [Corner sets and face interiors](MOResearchNotes/CubeDirectionPatterns.lean)

### Four fixed points in a digital image

`classification` says that a simple graph with at least five vertices fails to admit a digitally continuous self-map with exactly four fixed points if and only if it is isomorphic to the five-cycle. An edge may collapse to one vertex. The statement includes disconnected and infinite graphs. [Proof](MOResearchNotes/DigitalFixedPoints.lean)

For $3\le k<n$, `cycle_count` counts all digitally continuous endomorphisms of the labelled cycle $C_n$ fixing exactly $k$ vertices. It identifies the fixed vertices as a unique cyclic arc and gives the coefficient formula in the paper, including zero when the required exponent is negative. For every $n\ge5$, `complete_distribution` gives the number of maps for every possible fixed-set size. A fixed-point-free map of winding number zero corresponds to a skipped value in a walk around the cycle. Rotations and reflections give the remaining terms, with a different reflection count for odd and even cycles. The four-vertex retractions have a separate count and a fourth-order recurrence. [Full distribution](MOResearchNotes/CycleLowCounts.lean) · [Cycle maps](MOResearchNotes/CycleMapCounts.lean) · [Retractions](MOResearchNotes/CycleRetractions.lean)

### A planar graph whose square loses the fixed vertex property

`counterexample` proves that every endomorphism of the specified graph fixes a vertex and that a fixed-point-free endomorphism exists on its categorical square. `diameter_at_most_two` certifies connectivity. The integral drawing is checked over real segments, including the intersections of incident edges. Here every edge maps to an edge with distinct endpoints. [Proof and drawing](MOResearchNotes/PlanarGraphSquare.lean)

`universal_fixed_iff` identifies the constant centre tuple as the unique vertex fixed by every automorphism of any positive finite categorical power. The number of rooted closed walks of length five distinguishes it. `derangement` constructs a fixed-point-free endomorphism in every power with at least two factors. [All finite powers](MOResearchNotes/PlanarPowerAutomorphisms.lean)

### Diagonal intersections in a polygon on the integer parabola

`actual_crossings` identifies the finite set being counted with intersections of distinct real open chords. `intersection_asymptotic` proves $I(n)\sim \frac{n^4}{24}$ by an elementary argument. Its quantitative version, `elementary_power_saving`, bounds the deficit by $O(n^{\frac{95}{24}})$. `logarithmic_lower` gives the lower bound $\Omega(n^3\log n)$. The finer upper bound $O(n^3(\log n)^5)$ in `actual_error` invokes de la Bretèche’s Corollary 1.4 as the explicit hypothesis `BretecheEstimate`, whose definition specifies the finite set of arithmetic sextuples. [Real crossings and finer estimate](MOResearchNotes/ParabolaIncidence.lean) · [Leading term](MOResearchNotes/ParabolaAsymptotic.lean) · [Elementary power saving](MOResearchNotes/ParabolaPowerSaving.lean) · [Lower bound](MOResearchNotes/ParabolaDefectLower.lean) · [Published arithmetic input](https://doi.org/10.1112/plms/pdm001)

`square_logarithmic_lower` improves the unconditional lower bound to $\Omega(n^3(\log n)^2)$ for the same crossing deficit. The proof constructs crossing pairs on rational vertical lines, counts primitive ratios uniformly for a positive density of denominators, and sums the resulting losses. For the integer vertical lines, `integer_asymptotic` gives $\frac{n^3\log(n)}{\pi^2}+O(n^3)$ for the sum of the actual crossing pairs minus distinct crossing points. The constant comes from the harmonic average of the totient and the number of triples of vertices. [Rational lines](MOResearchNotes/ParabolaSliceFamilies.lean) · [Uniform count](MOResearchNotes/ParabolaDyadicSlices.lean) · [Deficit theorem](MOResearchNotes/ParabolaSummation.lean) · [Integer slices and their leading coefficient](MOResearchNotes/ParabolaIntegerDeficit.lean)

### Even counts of rooted trees in checkerboard plane graphs

`family_counts` gives the numbers of vertices, edges, black triangles and outward trees for all $k$. The final count is $16\cdot3^k$. Each tree is a choice of parents in the constructed graph with every parent chain ending at the root. The rotation system identifies the cycles bounding the black and white faces, checks connectivity, and has Euler characteristic two. The usual realization of a connected oriented rotation system then gives a sphere. The paper describes the planar realization by gluing at a root. [Trees](MOResearchNotes/RootedTreeParity.lean) · [Embedding](MOResearchNotes/CheckerboardEmbedding.lean)

The reduced incoming Laplacian remembers more than the number of rooted trees. `cokernelEquiv` identifies its cokernel as an abelian group with $\mathbb Z/16\mathbb Z\oplus(\mathbb Z/3\mathbb Z)^k$. The equivalence is given by explicit residues on the base and each attached block. [Laplacian and residues](MOResearchNotes/TreeCokernel.lean)

### The first variation of a turning cyclic polygon

`hull_area` sorts the original and rotated angular vertex lists and calculates the shoelace area through the first crossing. `first_variation` gives its right derivative from the squared Cartesian side lengths. For closed angular sets, the paper identifies the hull area with an arclength integral by removing the complementary circular segments. Starting from this representation, `compact_expansion` proves the second-order formula for the turned set, including the contribution carried by its angular measure. The companion module constructs the complementary gaps and proves the quarter-squared-chord derivative for closed vertex sets, including the countable case. [Finite polygon](MOResearchNotes/TurningHull.lean) · [Convex hull support lines](MOResearchNotes/CircleSupport.lean) · [Compact angular sets](MOResearchNotes/CompactTurningHull.lean) · [Canonical gaps and chords](MOResearchNotes/TurningGapLengths.lean)

For two finite gap lists, `mean_from_gap_lengths` evaluates the angular double integral for the mean area of the two rotated configurations. For independent uniform rotations, `expected_area_deficit` gives the integral of the minimum-gap survival probability. `physical_leading_limit` gives the limit $\frac{4\pi^3R^2}{n^2}$ for the mean area deficit multiplied by the square of the number of copies. `physical_exponential_comparison` compares configurations with the same number of vertices. The regular-polygon recurrence and its explicit two-term error then give the expansion in the paper. These results use the angular area integral and the paper’s geometric identification with hull area. [Two configurations](MOResearchNotes/TurningMeanArea.lean) · [Independent rotation law](MOResearchNotes/TurningIndependentRotations.lean) · [Recurrence and error](MOResearchNotes/TurningGapTails.lean)
