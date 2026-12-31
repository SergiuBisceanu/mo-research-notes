# The formal statements

The links below lead to the Lean statements behind each paper. The [original audit](Audit.lean) and [companion audit](FurtherAudit.lean) list the selected declarations and check their axioms. The [Brownian geometry](checks/brownian-geometry/Audit.lean), [Gauss](checks/gauss/Audit.lean) and [short presentations](checks/short-groups/Audit.lean) audits check every declaration in their respective libraries.

### Brownian exit probabilities and the Riemann mapping theorem

[Paper](papers/brownian-geometry/paper.pdf) · [MathOverflow question](https://mathoverflow.net/questions/515949) · [Proof by page](papers/brownian-geometry/PROOFS.md) · [Lean imports](BrownianGeometry.lean) · [Audit](checks/brownian-geometry/Audit.lean) · [Kernel replay](checks/brownian-geometry/Replay.lean) · [Transcript](checks/brownian-geometry/replay.txt)

[`Jordan.riemann_mapping`](BrownianGeometry/Mapping.lean) identifies the graph of the normalized conformal bijection by three equalities of Brownian exit probabilities. It proves that the derivative never vanishes and that the map extends to a homeomorphism of the closures taking the three marks to their prescribed images.

The inputs are a [planar Brownian motion](BrownianGeometry/Motion.lean) and an [oriented](BrownianGeometry/Sense.lean) Jordan–Schoenflies presentation of the marked domain. The proof starts with these data. The construction of Wiener measure and the Jordan–Schoenflies theorem lie outside it.

[`Jordan.signed_count`](BrownianGeometry/Count.lean) proves the normalized crossing identity for every polygonal path and all sufficiently small radii. [The order argument](BrownianGeometry/Bands.lean) precedes injectivity. [The mean and variance of the transported exit](BrownianGeometry/Recovery.lean) give the inverse and establish surjectivity. All names here omit `BrownianGeometry.`.

### Gauss’s cubic units and a lattice sum

[Paper](papers/gauss-cubic-units/paper.pdf) · [Statement-by-statement audit](papers/gauss-cubic-units/PROOFS.md) · [Manuscripts and readings](papers/gauss-cubic-units/SOURCES.md) · [Lean imports](Gauss.lean) · [Audit](checks/gauss/Audit.lean) · [Kernel replay](checks/gauss/Replay.lean) · [Transcript](checks/gauss/replay.txt)

The [proof map](papers/gauss-cubic-units/PROOFS.md) follows the text, displays and figures in page order. The audit checks each declaration against its defining module. The transcription, attribution and historical interpretation are discussed in the [source notes](papers/gauss-cubic-units/SOURCES.md). All Lean names here omit `Gauss.`.

**§§1–2.** A triple lists coefficients of $1,\nu,\nu^2$. The [power basis and norm](Gauss/OrderBasis.lean) identify this model with $\mathbb Z[\nu]$ for $\nu^3=n$ a positive noncube. [`PaperOpening.half_step`](Gauss/PaperOpening.lean) proves (1) with the signed divisor. The real absolute value can decrease indefinitely without producing a unit. At $n=3$, [`PaperOpening.counterexample`](Gauss/PaperOpening.lean) gives the primitive rows $\nu^2(\nu^2-2)^j$ of norm nine. The same file checks the steps at 41 and 2, the signs and the inverse powers.

**§§3–4.** Append $2A$ to $A,B,C$. For the fourth row the result is $46,58,73,92$. Successive quotients give the three fractions, and successive differences give the preceding row $12,15,19$. The [substitution below the decimals](papers/gauss-cubic-units/figures/substitution.jpg) specializes to $T(x,y,z)=(y-x,z-y,2x-z)$. [`TableOrbit.table_directions`](Gauss/TableOrbit.lean) proves that $T$ runs up the right half of the table and down the left half when both are read in descending powers.

[`PaperOpening.decimal_columns`](Gauss/PaperOpening.lean) verifies the twelve proposed truncations. The [three expansions](Gauss/Brouillons.lean) and [`PaperMean.equation_two`](Gauss/PaperMean.lean) give the factorizations. For any family of integral triples with $0\ne t\to0$, [`PaperMean.equation_three`](Gauss/PaperMean.lean) proves $\rho\to0$, eventual nonvanishing of $ABC$ and both relative estimates in (3). For $0<|t|\le1/4$ the bounds are

$$
\left|\frac{G-\nu}{t^2/B}-1\right|\le13\rho,\qquad
\left|\frac{G-\nu}{\delta}-1\right|\le11\rho.
$$

**§§5–6, Theorem 1.** [`Products.theorem_one`](Gauss/PaperSeries.lean) gives the logarithmic value for either primitive cube root, omitting the origin. It covers symmetric rows and square and disc cutoffs in both the integer and the drawn coordinates. The proof uses [Euler’s row formula and the two series](Gauss/PaperSeries.lean), [Jacobi’s identity](Gauss/Jacobi.lean) and the [dissection and reciprocity](Gauss/PaperProducts.lean) in (4) and (5).

The arcs in the [lattice plate](papers/gauss-cubic-units/lattice.pdf) pair rows $r$ and $-r$ in each column. [`Products.paired_prefix`](Gauss/LatticePlate.lean) gives the sum of the first $k$ pairs of weights as $-(k\bmod 3)$. For the common limit $S$, [`TableOrbit.recover_fourth`](Gauss/TableOrbit.lean) gives

$$
3\exp\left(\frac{6\sqrt3}{\pi}S\right)=\varepsilon^4=46\alpha^2+58\alpha+73,\qquad
\alpha=\sqrt[3]{2},\quad\varepsilon=1+\alpha+\alpha^2.
$$

For $Q(m,n)=m^2+mn+n^2$, put

$$
a(u)=\sum_{\mathbb Z^2}u^{Q(m,n)},\qquad
b(u)=\sum_{\mathbb Z^2}\zeta^{m-n}u^{Q(m,n)},\qquad
c(u)=\sum_{\mathbb Z^2}u^{Q(m+1/3,n+1/3)}.
$$

The [finite coefficient identity](Gauss/ThetaFinite.lean) and [dominated convergence](Gauss/ThetaLimit.lean) give $b(u)=P(u)^3/P(u^3)$ by [`Products.Theta.b_product`](Gauss/ThetaB.lean) for $\lvert u\rvert<1$. For $0<u<1$, [`Products.Theta.cubic_series`](Gauss/ThetaAC.lean) proves absolute convergence and $a^3=b^3+c^3$. At $q=e^{-2\pi/\sqrt3}$, [`Products.Theta.specialization`](Gauss/ThetaAC.lean) gives $b(q)=c(q)$ and $a(q)/b(q)=1+x=\sqrt[3]{2}$.

**§7.** Put $\alpha=\sqrt[3]{2}$ and $K=\mathbb Q(\alpha)$. For either primitive cube root of unity and every complex $s$ with $\Re s>1$, [`Continuation.equation_six`](Gauss/PaperContinuation.lean) gives

$$
S(s)=2\frac{\zeta_K(s)}{\zeta_{\mathbb Q}(s)}
     +\frac{3^{1-2s}-3^{-s}}{2}Z(s).
$$

Both zeta functions in this statement count ideals by norm. [`Continuation.rational_eq`](Gauss/PaperContinuation.lean) identifies the denominator with the Riemann zeta function. Write $\omega=(-1+\sqrt{-3})/2$.

- The columns $3\mid m$ contribute the multiple of $Z(s)$ by [`Products.divisible_value`](Gauss/Absolute.lean). On the remaining columns, [reflection and rotation](Gauss/IdealCharacter.lean) leave the pairs $m,r$ of opposite parity. Each ideal of $\mathbb Z[\omega]$ prime to six has [exactly two generators of the form $m+r\sqrt{-3}$](Gauss/EisensteinIdeal.lean), differing by sign. Summation over these pairs gives twice the [ideal character series](Gauss/EisensteinSeries.lean).
- [`Cubic.ideal_quotient`](Gauss/ZetaIdentity.lean) identifies this last series with $\zeta_K/\zeta_{\mathbb Q}$. The [character factors](Gauss/CharacterFactor.lean) and the [Kummer–Dedekind calculation](Gauss/CubicLocal.lean) agree prime by prime after removing the rational factor. For primes $p\equiv1\bmod 3$, [`Cubic.cubic_iff`](Gauss/FullCriterion.lean) proves Gauss’s criterion $2\in(\mathbb F_p^\times)^3\iff p=x^2+27y^2$ by a [Jacobi sum](Gauss/CubicCriterion.lean). The [finite products](Gauss/EulerSieve.lean) pass to the limit by [absolute convergence](Gauss/IdealEuler.lean).

Applying Eisenstein’s criterion at 2 to the equation for $\alpha$ and at 3 to that for $\alpha+1$ gives the [integral basis $1,\alpha,\alpha^2$ and discriminant $-108$](Gauss/CubicField.lean). The [Minkowski bound](Gauss/CubicClass.lean) is less than 3 and the unique prime over 2 is $(\alpha)$. Thus $h_K=1$. With signature $(1,1)$ and torsion order two, the [class number formula](Gauss/ClassFormula.lean) determines the limit of $(s-1)\zeta_K(s)$ along the real axis.

Write $W$ for the sum weighted by $\zeta^m$. A [finite difference](Gauss/LatticeContinuation.lean) in the weighted direction continues both $S$ and $W$ holomorphically to $\Re s>1/2$. The identities

$$
2W=(3^{1-s}-1)Z,\qquad 2\zeta_K=\zeta_{\mathbb Q}(S-3^{-s}W)
$$

give the meromorphic continuations there. The functions [agree with the original lattice sum](Gauss/EllipsePole.lean) and [ideal series](Gauss/CubicContinuation.lean) throughout $\Re s>1$. At one, [`Continuation.Zext_pole`](Gauss/EllipsePole.lean) and [`Continuation.Kext_pole`](Gauss/CubicContinuation.lean) give simple poles with residues $\pi/\sqrt3$ and $\pi R_K/(3\sqrt3)$. Each [pole certificate](Gauss/SimplePole.lean) includes the order, leading Laurent coefficient, holomorphic remainder and normalized contour integral.

The [ellipse count](Gauss/EllipseCount.lean) fixes the first residue by a real limit, also obtained by [integral comparison](Gauss/Residue.lean). The [column term](Gauss/Value.lean) therefore tends to $-\pi\log 3/(6\sqrt3)$. Comparing (6) with Theorem 1 gives

$$
R_K=\frac{3\sqrt3}{2\pi}S+\frac{1}{4}\log 3=\log(1+\alpha+\alpha^2).
$$

[`Cubic.fundamental_by_series`](Gauss/SectionSeven.lean) deduces that $1+\alpha+\alpha^2$ generates the units modulo torsion. The [audit](checks/gauss/Audit.lean) checks that this proof uses (6) and the class number formula and is independent of [`Units.classification`](Gauss/Units.lean). The latter gives a [second computation of the regulator](Gauss/CubicRegulator.lean). [`Continuation.dedekind_residue`](Gauss/CubicContinuation.lean) gives the logarithmic residue. The [two continued values](Gauss/PaperContinuation.lean) are $S(1)=S$ and $W(1)=-\pi\log 3/(2\sqrt3)$.

The [real embedding](Gauss/OrbitBySeries.lean) removes the torsion ambiguity for norm-one triples. [`TableOrbit.one_orbit`](Gauss/TableOrbit.lean) deduces from the series that

$$
x^3+2y^3+4z^3-6xyz=1\quad\Longleftrightarrow\quad
\exists!\,j\in\mathbb Z,\quad (z,y,x)=T^j(0,0,1).
$$

**§8, Proposition 2.** [`PaperMean.first_reversal`](Gauss/PaperMean.lean) compares the actual corrected means on the first fourteen powers of $\varepsilon$. The averaged correction is closer for $1\le j\le13$. The marginal correction is closer at $14$.

For a unit $\eta>1$ of $\mathbb Z[\nu]$, [`PaperPowers.canonical_table`](Gauss/PaperPowers.lean) supplies the unique table of inverse powers. [`PaperPowers.proposition_two_sharp`](Gauss/PaperSharp.lean) gives the joint limit curve and the absolute limsups $12$ and $2\sqrt3$ on each progression $j=mk+N$, $m>0$, with normalization $\eta^{9j/2}/\nu$. The [polar identities](Gauss/PaperPolar.lean) hold on every positive row and the [remainder estimates](Gauss/PaperUniform.lean) are uniform in the angle.

Let $L$ be the limsup of the absolute normalized error for fixed real weights $u+v+w=1$. Then

$$
L\ge 2\sqrt3+3\sqrt3\,|u+v\zeta+w\zeta^2|.
$$

Equality holds exactly at equal weights. [`PaperPowers.local_sharp`](Gauss/PaperSharp.lean) shows that the coefficient $3\sqrt3$ cannot be increased even locally. The [axis crossings](Gauss/PaperFigure.lean) yield [arbitrarily large relative gains](Gauss/PaperPowers.lean) in both directions along every progression.

### Two positive oscillatory integrals

`oscillatory_integrals` states the sine and cosine conjectures on the original interval $[-1,1]$, with the floor in $N$, the two conditions on $\sin(2\xi)$ and the sign of $\sin\xi$. The certificate proves the endpoint integral identity, the half-integer root comparison, positivity on the remaining interval, and the change of variables. [Proof](MOResearchNotes/OscillatoryIntegrals.lean)

For a fixed total displacement of the roots, `endpoint_bound` gives the minimum of the signed endpoint functional. Moving only the last root attains it. From degree three onward, `equality_rigidity` shows that this is the only minimizing displacement. The bound also holds for every linear functional nonnegative on the lower Newton basis elements. The refinement `second_bound` keeps the next coefficient $\sum_j(1+u_j)\sum_{i<j}u_i$, giving a quantitative extra term when a displacement occurs before the last root. [Displacement and equality](MOResearchNotes/OscillatoryStability.lean)

### The square factor in a bordered Legendre determinant

`sun` states that if $p=4m+1=x^2+4y^2$ is prime and $y>0$, there is one positive integer $t$, divisible by $m$, such that $|T(d,p)|=2^{2m}yt^2$ for every quadratic nonresidue $d$. Here $T$ is the determinant of the actual integer matrix including its border. The proof constructs the column permutation, diagonalizes the circulant, proves Galois descent for the product over inverse pairs, evaluates the exceptional Jacobi sum, and verifies nonvanishing modulo $p$. [Main theorem](MOResearchNotes/SunConjecture.lean) · [Spectrum](MOResearchNotes/SunSpectrum.lean) · [Integer square](MOResearchNotes/BorderedLegendreDeterminant.lean) · [Jacobi sum](MOResearchNotes/Jacobsthal.lean) · [Nonvanishing](MOResearchNotes/SunNonvanishing.lean)

The paper constructs the trace polynomial directly. In [SunTrace](MOResearchNotes/SunTrace.lean), `kernel_identity` verifies the three-term recurrence and `trace_factor` proves the factorization at every root except $-1$, including over finite fields. `trace_agreement` identifies its signed product with the one in the original proof. The resultant interpretation is given in the paper. The [integer check](checks/sun_trace.py) independently compares multiplication matrices with direct bordered determinants.

`legendre_mode` evaluates each nonconstant Fourier mode modulo $p$ by a binomial coefficient. With $p=4m+1$ and $N=2m$, `all_signs` proves that the integer determinant has the sign of the least absolute residue of $N\binom{N}{m}d^m$ for every nonresidue $d$. The square factor also has a distinguished signed root once a primitive root is chosen. `root_residue` constructs that integer from the inverse pairs of modes and computes its residue modulo $p$. [Fourier modes](MOResearchNotes/SunBinomialModes.lean) · [Sign](MOResearchNotes/SunUniformSign.lean) · [Signed root](MOResearchNotes/SunRootResidue.lean)

### A Hamming obstruction to a permutation equation

`sharp_hamming_obstruction` proves $k\le d(x^2\sigma,\tau x)$ for every permutation of the $3k$ letters. For $k\ge2$, `attained` constructs an optimizer by joining examples on two and three triples. The exceptional one-triple lower bound is two (`one_triple`), attained by taking $x=\tau$. `minimum_errors` combines both cases in one minimum statement. `sharp_symmetric_group_counterexample` transfers the bound and conjugacy to the standard symmetric group. The previous $n/9$ bound remains a corollary. [Proof](MOResearchNotes/PermutationEquation.lean)

For two involutions on any finite set, `ExactPermutationEquation.classification` settles exact solvability. At each cycle length divisible by three, the number of exchanged pairs of product cycles must equal the number of individually preserved cycles plus a nonnegative multiple of three. The proof constructs a reversible cube root whenever the condition holds. [Criterion](MOResearchNotes/ExactPermutationEquation.lean) · [Interlacing](MOResearchNotes/ReversibleCubeRoots.lean)

### Extremal bases and the vertices of a cube

`classification` gives the dimension criterion for the existence of a non-extremal basis. `witness_count` applies to an arbitrary family of directions. `sharp_witness_count` exhibits bases attaining the bound. The formal basis and norm are those of the real coordinate space with its sup norm. [Proof](MOResearchNotes/ExtremalBases.lean)

`half_step` proves the uniform half-cube bound, and `cube_capacity` gives the exact X-ray number $2^{n-1}$ in dimension $n\ge1$. `nearby_prescribed_basis` realizes any prescribed union of at most $n$ antipodal corner pairs by bases arbitrarily close to the coordinate basis, for $n\ge2$. For the relative interiors of codimension-two faces, `ridge_capacity` gives the exact threshold for $r+1$ directions, namely $n\le 2^r$. [Corner sets and face interiors](MOResearchNotes/CubeDirectionPatterns.lean)

### Four fixed points in a digital image

`classification` says that a simple graph with at least five vertices fails to admit a digitally continuous self-map with exactly four fixed points if and only if it is isomorphic to the five-cycle. In fact `retraction_classification` shows that outside the exceptional case the four fixed points can be the entire image. An edge may collapse to one vertex. The statement includes disconnected and infinite graphs. [Proof](MOResearchNotes/DigitalFixedPoints.lean)

For $3\le k<n$, `cycle_count` counts all digitally continuous endomorphisms of the labelled cycle $C_n$ fixing exactly $k$ vertices. It identifies the fixed vertices as a unique cyclic arc and gives the coefficient formula in the paper, including zero when the required exponent is negative. For every $n\ge5$, `complete_distribution` gives the number of maps for every possible fixed-set size. A fixed-point-free map of winding number zero corresponds to a skipped value in a walk around the cycle. Rotations and reflections give the remaining terms, with a different reflection count for odd and even cycles. The four-vertex retractions have a separate count and a fourth-order recurrence. [Full distribution](MOResearchNotes/CycleLowCounts.lean) · [Cycle maps](MOResearchNotes/CycleMapCounts.lean) · [Retractions](MOResearchNotes/CycleRetractions.lean)

### A planar graph whose square loses the fixed vertex property

`counterexample` proves that every endomorphism of the specified graph fixes a vertex and that a fixed-point-free endomorphism exists on its categorical square. `diameter_at_most_two` certifies connectivity. The integral drawing is checked over real segments, including the intersections of incident edges. Here every edge maps to an edge with distinct endpoints. [Proof and drawing](MOResearchNotes/PlanarGraphSquare.lean)

`universal_fixed_iff` identifies the constant centre tuple as the unique vertex fixed by every automorphism of any positive finite categorical power. Its closed neighbourhood is the only one with no degree divisible by five. The proof of `center_fixed` uses the product rule for vertex degrees. The earlier closed-walk counts remain available. `derangement` constructs a fixed-point-free endomorphism in every power with at least two factors. [All finite powers](MOResearchNotes/PlanarPowerAutomorphisms.lean)

### Diagonal intersections in a polygon on the integer parabola

`actual_crossings` identifies the finite set being counted with intersections of distinct real open chords. `intersection_asymptotic` proves $I(n)\sim \frac{n^4}{24}$ by an elementary argument. `elementary_power_family` bounds the deficit by $O_\varepsilon(n^{23/6+\varepsilon})$ for every $\varepsilon>0$. The earlier `elementary_power_saving` is the case $\varepsilon=1/8$. `logarithmic_lower` gives the lower bound $\Omega(n^3\log n)$. The finer upper bound $O(n^3(\log n)^5)$ in `actual_error` invokes de la Bretèche’s Corollary 1.4 as the explicit hypothesis `BretecheEstimate`, whose definition specifies the finite set of arithmetic sextuples. [Real crossings and finer estimate](MOResearchNotes/ParabolaIncidence.lean) · [Leading term](MOResearchNotes/ParabolaAsymptotic.lean) · [Elementary power saving](MOResearchNotes/ParabolaPowerSaving.lean) · [Lower bound](MOResearchNotes/ParabolaDefectLower.lean) · [Published arithmetic input](https://doi.org/10.1112/plms/pdm001)

`square_logarithmic_lower` improves the unconditional lower bound to $\Omega(n^3(\log n)^2)$ for the same crossing deficit. The proof constructs crossing pairs on rational vertical lines, counts primitive ratios uniformly for a positive density of denominators, and sums the resulting losses. For the integer vertical lines, `integer_asymptotic` gives $\frac{n^3\log(n)}{\pi^2}+O(n^3)$ for the sum of the actual crossing pairs minus distinct crossing points. The constant comes from the harmonic average of the totient and the number of triples of vertices. [Rational lines](MOResearchNotes/ParabolaSliceFamilies.lean) · [Uniform count](MOResearchNotes/ParabolaDyadicSlices.lean) · [Deficit theorem](MOResearchNotes/ParabolaSummation.lean) · [Integer slices and their leading coefficient](MOResearchNotes/ParabolaIntegerDeficit.lean)

### Even counts of rooted trees in checkerboard plane graphs

`family_counts` gives the numbers of vertices, edges, black triangles and outward trees for all $k$. The final count is $16\cdot3^k$. Each tree is a choice of parents in the constructed graph with every parent chain ending at the root. The rotation system identifies the cycles bounding the black and white faces, checks connectivity, and has Euler characteristic two. The usual realization of a connected oriented rotation system then gives a sphere. The paper describes the planar realization by gluing at a root. [Trees](MOResearchNotes/RootedTreeParity.lean) · [Embedding](MOResearchNotes/CheckerboardEmbedding.lean)

The reduced incoming Laplacian remembers more than the number of rooted trees. `cokernelEquiv` identifies its cokernel as an abelian group with $\mathbb Z/16\mathbb Z\oplus(\mathbb Z/3\mathbb Z)^k$. `base_relations` solves the relations in an arbitrary abelian group. The equivalence is given by explicit residues on the base and each attached block. [Laplacian and residues](MOResearchNotes/TreeCokernel.lean)

### The first variation of a turning cyclic polygon

`hull_area` sorts the original and rotated angular vertex lists and calculates the shoelace area through the first crossing. `first_variation` gives its right derivative from the squared Cartesian side lengths. For closed angular sets, the paper identifies the hull area with an arclength integral by removing the complementary circular segments. Starting from this representation, `compact_expansion` proves the second-order formula for the turned set, including the contribution carried by its angular measure. The companion module constructs the complementary gaps and proves the quarter-squared-chord derivative for closed vertex sets, including the countable case. [Finite polygon](MOResearchNotes/TurningHull.lean) · [Convex hull support lines](MOResearchNotes/CircleSupport.lean) · [Compact angular sets](MOResearchNotes/CompactTurningHull.lean) · [Canonical gaps and chords](MOResearchNotes/TurningGapLengths.lean)

For two finite gap lists, `mean_from_gap_lengths` evaluates the angular double integral for the mean area of the two rotated configurations. For independent uniform rotations, `expected_area_deficit` gives the integral of the minimum-gap survival probability. `physical_leading_limit` gives the limit $\frac{4\pi^3R^2}{n^2}$ for the mean area deficit multiplied by the square of the number of copies. `physical_exponential_comparison` compares configurations with the same number of vertices. `all_order_error` bounds the error after any number of substitutions in the regular-polygon recurrence by the first omitted product. The two-term estimate follows by specialization. These results use the angular area integral and the paper’s geometric identification with hull area. [Two configurations](MOResearchNotes/TurningMeanArea.lean) · [Independent rotation law](MOResearchNotes/TurningIndependentRotations.lean) · [Recurrence and error](MOResearchNotes/TurningGapTails.lean)

### Pairwise products of four integers and an ideal tetrahedron

At every positive determinant, `unique_orbit_representative` gives each integral point on the forward sheet a unique nonnegative representative under the four face reflections. The proof uses height descent and the three-step braid relation. The polynomial determinant identity is `hermitian_determinant`. The five coordinate substitutions generate the product of the reflection subgroup and the coordinate permutations. Lean verifies the substitutions on Eisenstein integer inputs, normality and trivial intersection, and the subgroup index 24 in `reflection_index`. [Reflections and descent](MOResearchNotes/SixProducts.lean) · [Substitutions and the index](MOResearchNotes/SixProductsGroups.lean)

For a point with $z$ zero coordinates, `chamber_stabilizer_order` proves that its stabilizer has order $(z+1)!$. In the interior, on a facet, and on an edge, `chamber_accounting` therefore uses weights $1$, $\frac{1}{2}$ and $\frac{1}{6}$. `closed_accounting` gives the nonnegative count. The proof now finds the difference first (`boundary_count`), using only the ternary formula. `chamber_midpoint` then computes the average with the edge correction $2\tau(n)$. The ternary formula `six_hurwitz_eq` is proved for every positive determinant by sorting Selling’s coordinates, identifying the reduced binary forms, and counting their possible signs. [Stabilizers](MOResearchNotes/SixProductsStabilizers.lean) · [Wall orders](MOResearchNotes/SixProductsWallOrders.lean) · [Chamber counts](MOResearchNotes/SixProductsCounts.lean) · [Hurwitz weights and the counting theorem](MOResearchNotes/SixProductsMordell.lean)

For every integer $n>0$, `six_products_formula` proves both the positive and the nonnegative counting formulas. The companion theorem `six_products_card_formula` states them for the cardinalities of the ordered solution sets. The Hurwitz term is evaluated by the signed reduced-form count at discriminant $-4n$, including imprimitive forms. [Counting theorems](MOResearchNotes/SixProductsFormula.lean) · [Solution sets](MOResearchNotes/SixProductsCardinalities.lean)

The projective special linear group is the image of the determinant-one matrices over the Eisenstein integers acting on forms. Its kernel in the matrix group is $\{\pm I\}$. The indices $24$ and $4$ give `projective_mass_comparison`. For the residue, marking a form with a primitive vector gives a norm congruence. Comparing its coefficients with those at determinant one cancels the contribution of common divisors of the two vector entries. The residue of each form is $4\pi^2/(3n)$, and the chamber count gives $\mu(1)=1/6$. The theorem `common_residue` identifies the right-hand limit of the weighted vector series with the residue of the Euler expression at two. The summatory asymptotic is proved in the paper. [Projective mass](MOResearchNotes/SixProductsProjectiveMass.lean) · [Marked forms](MOResearchNotes/SixProductsMarked.lean) · [Prime-power factors](MOResearchNotes/SixProductsLocalFactor.lean) · [Epstein residue](MOResearchNotes/SixProductsEpstein.lean) · [Paper](papers/six-products/paper.pdf)

`represented_iff` proves the complete eighteen-element exception list unconditionally. A fixed sum of thirteen for the first three coordinates handles all integers from 57 on. The separate theorem `formula_through_100` checks the counting formula directly in the kernel for every positive determinant through 100. Its solution set is proved exhaustive at every determinant, and its right side independently enumerates divisors and reduced forms. [Exceptions](MOResearchNotes/SixProductsExceptions.lean) · [Finite arithmetic check](MOResearchNotes/SixProductsValues.lean) · [Python checks](checks/six_products.py)

For the five-variable chamber, `evenLatticeEquiv` identifies the integral coordinates with the even-sum lattice, and `lorentz_products` identifies the quadratic forms. Then `equal_local_counts` proves that the Lorentzian form and the sum of five squares have equally many representations of every residue modulo every integer greater than one. The proof constructs a quaternion of norm minus one and an equivalence of the two solution sets. The paper applies the definite and indefinite Siegel representation formulas to conclude that the chamber mass is $R_5(2n)/32$ for every positive $n$. [Congruence equivalence](MOResearchNotes/SixProductsFive.lean)

### Short presentations, large finite groups and busy beavers

Write $f(n)$ for the largest order of a finite group presented with at most $n$ relator letters and $f_{\mathrm{perf}}(n)$ for the same maximum over perfect groups. The [definitions](ShortGroups/Bounds.lean) count each occurrence of a generator or its inverse once. The [length argument](ShortGroups/Length.lean) removes empty relators and rules out unused generators. It proves that the finite list suffices and the maximum is attained. [Perfect groups](ShortGroups/Comparison.lean) use the same budget.

**What Lean proves.** [Theorem A](ShortGroups/FixedRules.lean) gives the two busy beaver comparisons. [Theorem B](ShortGroups/TheoremB.lean) gives the family with undecidable finiteness, including property (T), the uniform word algorithm and a polynomial cost bound. The [fixed presentation results](ShortGroups/Higman.lean) include Adian–Rabin for every Markov property, both directions of Higman’s theorem and the stronger conclusion with a single family of commuting involutions. The guide below records where the paper and the formal proofs take different routes.

#### The two length scales · §§1–22

The theorem [`linear_comparison`](ShortGroups/FixedRules.lean#L256-L278) gives a positive integer $C$ such that, for every $n\ge1$,

$$
 S(n)\le f_{\mathrm{perf}}(Cn)\le f(Cn),
 \qquad f(n)\le S(Cn).
$$

Here [S](ShortGroups/Beaver.lean) counts steps on a blank two-symbol tape with at most the indicated number of working states. The last write and move count. The theorem `states` gives the equivalent bounds $S(\lfloor\frac{n}{a}\rfloor)$ and $S(bn)$ for large $n$. In `bits` the corresponding budgets are $\left\lfloor\frac{n\lfloor\log_2 n\rfloor}{a}\right\rfloor$ and $bn\lfloor\log_2 n\rfloor$. This holds for every [effective universal clock](ShortGroups/Invariance.lean) that can run a fixed routine on literal input with at least the reported running time. The [binary machine](ShortGroups/Driver.lean) and [printing argument](ShortGroups/BinaryPrinter.lean) supply the change of units.

For a fixed effective machine $V$, `exponential_program_groups` gives a constant $C$ with the following property. For $m\ge16$ and a program $p$ of at most $m\lfloor\log_2 m\rfloor$ bits, there is a perfect group presented with at most $Cm$ letters. It is finite exactly when $V(p)$ halts. If $V(p)$ reports $t$, the group has order at least $2^{t+1}$. The theorem `effective_program_groups` gives the weaker bound $t$ as a corollary.

The paper counts all linear combinations of the prefixes of a word. Lean uses [distinct prefixes](ShortGroups/Assembly.lean) and gets the exponential bound from the clock of the [padded interpreter](ShortGroups/Interpreter.lean). A fixed prefix for $V$ preserves both halting and divergence. The statement quantifies over presentations for each input. The one-query reduction below computes the budget directly.

The proof uses [local rules](ShortGroups/UniversalRules.lean), [admissible nonzero words](ShortGroups/Tower.lean), a [binary counter](ShortGroups/Phases.lean), [short Steinberg presentations](ShortGroups/ShortFamily.lean) and the [length estimate](ShortGroups/Scale.lean). In [the finite-ring argument](ShortGroups/FiniteRing.lean), the two rectangles of §21 give a finite set of conjugates. A [shortest word](ShortGroups/FiniteConjugates.lean) in this set uses each letter fewer times than its order.

In §22 the two cuts may coincide. The empty middle word lets us change the intermediate index in a commutator without moving the cut. Thus the [induction](ShortGroups/MonomialRoots.lean) starts at length one. For an algebra given by $r$ generators, $s$ arithmetic operations and $b$ outputs set to zero, [`circuit_presentation`](ShortGroups/Algebra.lean#L17-L27) gives a rank-five Steinberg presentation in at most $20000(1+r)^2+100s+20b$ relator letters. The [rank-twelve printer](ShortGroups/RankTwelve.lean) retains its redundant two-letter names.

The [block lemma](ShortGroups/Transfer.lean#L365-L399) in §4 is proved in §§12–20. In Lean, `liftWord` expands a nonzero word, while `readWord` takes an arbitrary nonzero word and recovers one letter per block, losing at most four blocks in total. The abstract [Tower](ShortGroups/Tower.lean) argument allows a loss of six. Only the existence of a constant matters.

The [sampling argument](ShortGroups/Sampling.lean) in §§12–13 uses the fact that the distance between successive block starts stabilizes modulo the period. `stride_stable` proves this has happened by the time two delimiters fit in a window. The definition `encode` stores the symbols in that final order. The formula for the inverse permutation follows in `encode_formula`.

In §§18–19 the first row contains the verifier twice, as instructions and as ordinary input. A local test checks a tape square against the three above it. Lean uses [three-bit tests on gates](ShortGroups/Vendor/Formulas/Tableaux.lean) and divides the work among [parallel checks](ShortGroups/Parallel.lean) sharing the same guessed data. A [clock](ShortGroups/SlowClock.lean) reporting $2^t$ for a halt at time $t$ keeps the record of a run short enough. The [fixed point](ShortGroups/FixedRules.lean) uses an adaptation of the arithmetic interpreter and computation tableau from OpenAI’s periodic-group proof. [Source, changes and license](ShortGroups/Vendor/README.md)

The stronger reduction [`linear_queries`](ShortGroups/BeaverDegree.lean#L127-L151) needs one upper bound at a linearly larger argument. The remaining computation is primitive recursive. Given $T\ge f_{\rm perf}(Cn)$, [simulate the machines](ShortGroups/BeaverDegree.lean#L97-L120) for $T$ steps to recover $S(n)$. Given $T\ge S(Cn)$, [bound the search](ShortGroups/ReadOrder.lean#L100-L162) for a finite cover and a count of the corresponding Cayley ball. A cover gives an upper bound $b$ on the order. The ball of radius $b$ gives the exact answer. Requiring a witness to perfection in the same search gives $f_{\rm perf}(n)$ as well as $f(n)$ from the same $T$. The paper instead searches for a multiplication table and tests perfection in the table. The [two degree comparisons](ShortGroups/BeaverDegree.lean#L168-L179) follow directly.

`degree` and `perfect_degree` identify both Turing degrees with $\mathbf 0'$. The [upper reduction](ShortGroups/Degree.lean) asks which searches for finite covers terminate. The [perfect case](ShortGroups/Perfect.lean) also checks for trivial abelianization. For the [running time bound](ShortGroups/Search.lean) a cover alone suffices. For the exact order the oracle can test whether a smaller cover exists.

In the other direction, `one_query` and `perfect_one_query` compute a letter budget from a program code. One evaluation of any upper bound for $f$ or $f_{\mathrm{perf}}$, respectively, at the corresponding budget suffices to decide halting. The reduction only needs the budget, so it never has to print the presentation. `majorant`, `dominates` and `not_computable` give the oracle reduction, eventual strict domination of every computable function and noncomputability.

#### Finiteness given a word algorithm · §§23–31

Start with [theorem_B](ShortGroups/TheoremB.lean). A single primitive recursive function prints the presentations from bit strings. Their cost is polynomial in the input length. The same partial recursive procedure solves the word problem on every valid pair of words in these presentations. The groups are residually finite 2-groups with Kazhdan’s property (T). Finiteness is equivalent to halting, and no partial recursive test can answer it on the whole family, even if allowed to diverge elsewhere.

The definition `coloured` instantiates the construction for the fixed interpreter. The existence proof is in [ParameterFamily.lean](ShortGroups/ParameterFamily.lean). Here are the steps that account for the uniformity in the program.

* [Parameter.lean](ShortGroups/Parameter.lean) supplies a fixed program with its own text and the variable input. [ParallelStop.lean](ShortGroups/ParallelStop.lean) runs the input for as many steps as there are bits in the proposed rule. [ParameterTimed.lean](ShortGroups/ParameterTimed.lean) proves that a logarithmic starting width suffices, including the time spent copying and interpreting the input.
* In the paper the extra test at width $h$ declares all letters zero at once. Lean uses the length of the query as its timer. This is between $h$ and $2{,}000{,}000h$. A halt makes that query succeed. At an intermediate level some extra rules may therefore be accepted. [ParameterLevels.lean](ShortGroups/ParameterLevels.lean) proves the three facts needed to cover this interval. All ordinary rules still work, early checks give exactly the old answers, and eventually every unary zero declaration succeeds.
* [ParameterLayer.lean](ShortGroups/ParameterLayer.lean) proves the implications for one level. A surviving long word decodes to a survivor at the next level. Before the extra test can fire we can also expand a survivor. [ColoredIteration.lean](ShortGroups/ColoredIteration.lean) iterates these implications. The bound $2^h\ge 2{,}000{,}000D^2h$ ensures that a single expansion already covers the largest running time tested two levels later.

The infinite case uses two different features of the same words.

* [ColoredNil.lean](ShortGroups/ColoredNil.lean) proves nilpotence for matrices of every size over the augmentation ideal. Colours make a long product part of a sum over permutations. Two identical matrix units pair off the terms in characteristic two. The [higher levels](ShortGroups/Vendor/Algebra/PositiveMatrices.lean) supply enough colours even after increasing the matrix size to read whole blocks.
* [ColoredLayer.lean](ShortGroups/ColoredLayer.lean) locates the cuts, and [OddPhases.lean](ShortGroups/OddPhases.lean) assigns positions modulo arbitrarily large odd periods. The [graded transfers](ShortGroups/CyclicTransfer.lean) and [relocation by positions](ShortGroups/Relocation.lean) compare two powers of the same element of the stable Steinberg kernel. One exponent is a power of two and the other is odd. [Stability.lean](ShortGroups/Stability.lean) proves injectivity from rank 12 upwards by the action on columns in §38. This brings separation and the order calculation back to rank 12.

[ColoredKernels.lean](ShortGroups/ColoredKernels.lean) prints the kernel presentation using [Schreier rewriting](ShortGroups/SchreierKernels.lean). [Kazhdan.lean](ShortGroups/Kazhdan.lean) groups the twelve indices into three blocks of four and passes property (T) to this subgroup of finite index. [KazhdanAll.lean](ShortGroups/KazhdanAll.lean) also treats unequal blocks, including the rank five used in §35. The [source notes](ShortGroups/Vendor/README.md) identify the parts adapted from the OpenAI and SauersML formalizations.

The [ball algorithm](ShortGroups/Balls.lean) searches for both an equality proof and a finite quotient witnessing inequality. At least one search succeeds. The number of distinct elements in the ball of radius $b$ decides finiteness if we know that every finite possibility has order at most $b$.

In [TheoremB.lean](ShortGroups/TheoremB.lean), `two_degree`, `two_one_query` and `two_dominates` give degree $\mathbf 0'$, the one-query test and eventual strict domination of every computable function for the maximum $f_2$. With the [integer root](ShortGroups/ColoredGrowth.lean), `two_bits` gives positive integers $k,B$ such that for every sufficiently large $n$,

$
2^{\mathrm{BB}(\lfloor\sqrt[k]{n}\rfloor)}
\le f_2(n)\le f(n)\le \mathrm{BB}(Bn\lfloor\log_2 n\rfloor).
$

[OtherProperties.lean](ShortGroups/OtherProperties.lean) proves all three undecidability assertions in §31 for the same family. [Amenable.lean](ShortGroups/Amenable.lean) uses the Følner condition and the left regular representation. [LongPowers.lean](ShortGroups/LongPowers.lean) uses positions to find elements of arbitrarily large nilpotence index. [KernelExponent.lean](ShortGroups/KernelExponent.lean) bounds that index by twice a common group exponent, giving the conclusion without the restricted Burnside theorem. [ProTwo.lean](ShortGroups/ProTwo.lean) constructs the pro-2 completion, verifies its universal property and checks that the original relators present it in the pro-2 category.

#### One generator and two fixed presentations · §§32–34

A second row, left free of substitutions, distinguishes words that could cancel in characteristic two. In [DoubleWitness.lean](ShortGroups/DoubleWitness.lean), `PowerWitness.program_generators` identifies a particular generator of a finite presentation. Its order is greater than the reported halting time and is infinite on divergence. For the maximal generator order in finite perfect groups, `generator_bits`, `generator_states`, `generator_one_query` and `generator_degree` give both length comparisons, the one-query bound and degree $\mathbf 0'$.

For a fixed group, the input must go in a word. The distinction between order and equality is essential.

* In [PowerWitness.lean](ShortGroups/PowerWitness.lean), a product $X_w$ is nilpotent precisely on halting inputs. The highest-degree term of a matrix power distinguishes every positive power from the identity on the other inputs. [OrderProblem.lean](ShortGroups/OrderProblem.lean) prints words on nine fixed names by primitive recursion. [FixedOrder.lean](ShortGroups/FixedOrder.lean) presents the entire Steinberg group and proves `OrderProblem.presented_undecidable` for signed words in its generators. Undecidability also holds in the generated matrix subgroup. The separate arguments for residual finiteness and decidable equality of the matrix group are in the paper.
* To test equality introduce the marked word $u_w$. [Reader.lean](ShortGroups/Reader.lean) proves $u_w=X_wu_w$. Iteration gives zero when a power vanishes. For the converse, [FixedVector.lean](ShortGroups/FixedVector.lean) constructs a nonzero fixed vector, and [MarkerModel.lean](ShortGroups/MarkerModel.lean) uses it to distinguish $u_w$ from zero. The paper displays the path of suffixes. Lean represents all finite strings at once, with $s_\lambda$ prepending $\lambda$.
* [Markers.lean](ShortGroups/Markers.lean) gives the finite relations and [MarkerTest.lean](ShortGroups/MarkerTest.lean) proves the test in their quotient. [FiniteQuotient.lean](ShortGroups/FiniteQuotient.lean) and [WordProblem.lean](ShortGroups/WordProblem.lean) turn this into an ordinary finite presentation and words in its generators. The conclusion [Markers.novikov_boone](ShortGroups/NovikovBoone.lean) quantifies over one finite presentation and asserts that equality to the identity is undecidable.

The two fixed-group reductions in §§33–34 use the convenient period $2^{|p|+4}$. Computability is all that these reductions need. The sharp variable-presentation estimates use the shorter period.

#### One extra relation and the shift · §§35–37

[Higman.lean](ShortGroups/Higman.lean) proves three statements with no assumed universal group or machine.

* `Higman.higman` gives a single finitely presented group in which a finitely generated group embeds exactly when it is [recursively presented](ShortGroups/HigmanEnumeration.lean). In the reverse direction, [EnumerateSubgroup.lean](ShortGroups/EnumerateSubgroup.lean) enumerates the words on the chosen generators that are trivial in the ambient presentation.
* `OneRelation.one_relation` gives a single finitely presented perfect Kazhdan group and a primitive recursive list of signed words representing pairwise commuting involutions. Killing the indicated element collapses the group exactly on halting inputs. Every recursively presented group has an embedding chosen **before** the input is specified that remains injective in every nonhalting quotient.
* `adian_rabin_markov` proves undecidability for every isomorphism-invariant property with a finitely presented positive example and a finitely presented group that embeds in no group having the property. [AdianRabin.lean](ShortGroups/AdianRabin.lean) constructs the presentations, including the free product with the positive example.

The forward embedding passes through the units of one finitely presented algebra over $\mathbf F_2$. [HigmanGrid.lean](ShortGroups/HigmanGrid.lean) uses translations and permutations to select generators. [TapeModel.lean](ShortGroups/TapeModel.lean) and [TapeDevice.lean](ShortGroups/TapeDevice.lean) realize the machine equations by transformations of stacks. This implements the separation needed in §37 directly, where the paper uses history letters. [Shift.lean](ShortGroups/Shift.lean) proves the embedding of units into the Steinberg group, including multiplicativity in the group itself. [Collapse.lean](ShortGroups/Collapse.lean) and [OneRelation.lean](ShortGroups/OneRelation.lean) show what happens to the fixed copy after imposing a relator.

[OneRelationCost.lean](ShortGroups/OneRelationCost.lean) gives the quantitative version `OneRelation.Short.one_relation_short`. For each input of length at most $m$, with $m\ge 2$, the quotient has a presentation of cost at most $b$ with $b\lfloor\log_2 m\rfloor\le Cm$. The [dictionary](ShortGroups/Dictionary.lean) names short pieces before assembling the product. The signed word in the original presentation is primitive recursive. The short presentation uses auxiliary generators.

For comparison, [Google DeepMind’s Higman formalization](https://github.com/google-deepmind/formal-papers/blob/820146a0f38fccf07517ea32af5a3bb91f4d3ddc/PaperLib/GroupTheory/Presentation/HigmanEmbedding/Main.lean) gives the equivalence using benign subgroups. [Kegel, Li and Ren](https://github.com/LeanPool/lean-pool/blob/3391bb448634a1f234bac6e586887f2d54e2f4c6/LeanPool/SmallUndecidableGroups/AdianRabin.lean) formalize the Miller–Tancer and Gordon constructions from suitable presentations with undecidable word problem. These are independent approaches. The proofs here use the same algebra and root calculation for the universal embedding and the collapse.

#### Verification

Run `make replay-short-groups` to build the library, [audit the axioms](checks/short-groups/Audit.lean) and [replay the declarations](checks/short-groups/Replay.lean) starting with mathlib. The repository and standalone builds both passed with Lean and mathlib 4.24.0. All 21,418 declarations in 304 modules were replayed, including 14,419 theorem declarations and generated lemmas. The only axioms used were `propext`, `Quot.sound` and `Classical.choice`. Historical examples and the last remarks on other length conventions are outside these results.

[Paper](papers/short-groups/paper.pdf) · [Proof sketch](papers/short-groups/sketch.md) · [Audit output](checks/short-groups/replay.txt)
