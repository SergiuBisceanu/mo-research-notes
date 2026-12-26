# Gauss’s cubic units and a lattice sum

[Paper](paper.pdf) · [Manuscript details](SOURCES.md) · [Theorem guide](../../THEOREMS.md#gausss-cubic-units-and-a-lattice-sum) · [Kernel replay](../../checks/gauss/replay.txt)

Read the tables in page order. The links give Lean declarations with the common prefix `Gauss.` suppressed. Triples list the coefficients of $1,\nu,\nu^2$ in that order. The adjoint therefore has entries $(C,B,A)$. The general hypotheses are that $n$ is a positive integer which is not a cube and $\nu$ is its real cube root.

The proofs start from the transcribed integers and formulas. Handwriting, dates, attributions and the proposed reading of the marginal correction belong to the [source notes](SOURCES.md). The proofs cover the weights and marked loci in the figures. The drawings are typeset in TikZ.

## §§1–2 · The signed step and the first unit

| Passage | Lean |
| --- | --- |
| The opening lines at 41. The first divisor is $-14$, the absolute norms are $14,15$ and the new real absolute value is less than half the old one. | [`PaperOpening.first_five_41`](../../Gauss/PaperOpening.lean), [`PaperOpening.first_41`](../../Gauss/PaperOpening.lean) |
| Irrationality, the power basis and equality of the polynomial, determinant and field norms | [`PaperOpening.cube_root`](../../Gauss/OrderBasis.lean), [`PaperOpening.irrational_root`](../../Gauss/OrderBasis.lean), [`PaperOpening.order_basis`](../../Gauss/OrderBasis.lean), [`PaperOpening.order_norm`](../../Gauss/OrderBasis.lean), [`PaperOpening.field_norm`](../../Gauss/OrderBasis.lean) |
| $tF(t)=D$, $F(F(t))=Dt$, content and the signed integer $\ell=D/g^2$ | [`PaperOpening.identities`](../../Gauss/PaperOpening.lean), [`Descent.adjoint_pair`](../../Gauss/Descent.lean) |
| The prime obstruction, the inverse of $u_2$ and the strict choice of the constant coefficient | [`PaperOpening.prime_obstruction`](../../Gauss/PaperOpening.lean), [`Descent.inverse_of_last`](../../Gauss/Descent.lean), [`PaperOpening.irrational_monic`](../../Gauss/OrderBasis.lean), [`PaperOpening.choose_constant`](../../Gauss/PaperOpening.lean) |
| **(1)** including membership of the quotient in the order, its norm and both strict inequalities | [`PaperOpening.Reduction`](../../Gauss/PaperOpening.lean), [`PaperOpening.half_step`](../../Gauss/PaperOpening.lean), [`PaperOpening.can_iterate`](../../Gauss/PaperOpening.lean) |
| Fourth multiplier at 41. The positive-first-coordinate convention uses $49$ where the signed divisor is $-49$. | [`PaperOpening.fourth_41`](../../Gauss/PaperOpening.lean) |
| At $n=3$ each $\nu^2(\nu^2-2)^j$ is primitive of norm nine with $g=3$ and $\ell=1$. The multiplier is a unit. | [`PaperOpening.adj_mul`](../../Gauss/PaperOpening.lean), [`PaperOpening.content_unit`](../../Gauss/PaperOpening.lean), [`PaperOpening.counterexample`](../../Gauss/PaperOpening.lean) |
| The step starting at $\alpha$, its sign, the inverse and the least unit greater than one | [`PaperOpening.first_two`](../../Gauss/PaperOpening.lean), [`PaperOpening.least_unit`](../../Gauss/PaperOpening.lean) |
| The two sequences of powers, their adjoints and the nine transcribed pairs | [`PaperOpening.powers`](../../Gauss/PaperOpening.lean), [`PaperOpening.table_powers`](../../Gauss/PaperOpening.lean) |

## §§3–4 · The denominator and the correction

| Passage | Lean |
| --- | --- |
| Fourth power, unreduced quotients and twelve truncations | [`PaperOpening.fourth_power`](../../Gauss/PaperOpening.lean), [`PaperOpening.four_columns`](../../Gauss/PaperOpening.lean), [`PaperOpening.decimal_columns`](../../Gauss/PaperOpening.lean) |
| Positive coefficients, geometric and arithmetic means, the marginal subtraction | [`PaperOpening.column`](../../Gauss/PaperOpening.lean), [`PaperOpening.four_means`](../../Gauss/PaperOpening.lean), [`PaperOpening.actual_correction`](../../Gauss/PaperOpening.lean) |
| Three linear factors and **(2)** with its denominators. In the transcription Gauss’s letters are permuted. | [`PaperMean.three_errors`](../../Gauss/PaperMean.lean), [`PaperMean.equation_two`](../../Gauss/PaperMean.lean), [`Brouillons.expansions`](../../Gauss/Brouillons.lean) |
| $L>0$, $tL=D$, $N(F(t))=D^2$ and $\rho^2=\lvert t\rvert^3/\lvert D\rvert$ | [`SmallRows.coordinate_data`](../../Gauss/SmallRows.lean), [`Correction.norm_adjoint`](../../Gauss/Correction.lean) |
| The centered coordinates, sum of squares, homogeneous cubic and $t^2/B=X^2\delta$ | [`PaperMean.plane`](../../Gauss/PaperMean.lean), [`PaperMean.leading_terms`](../../Gauss/PaperMean.lean), [`PaperMean.cubic_order`](../../Gauss/PaperMean.lean) |
| **(3)** along any filter of integral triples with $t\to0$ and $t$ eventually nonzero. All three denominators are eventually nonzero. | [`PaperMean.relative_identities`](../../Gauss/PaperMean.lean), [`PaperMean.finite_relative`](../../Gauss/PaperMean.lean), [`PaperMean.equation_three`](../../Gauss/PaperMean.lean) |
| The relative errors are $(G-\nu)/(t^2/B)-1$ and $(G-\nu)/\delta-1$. For $0<\lvert t\rvert\le1/4$ their absolute values are at most $13\rho$ and $11\rho$. | [`PaperMean.rel₁`](../../Gauss/PaperMean.lean), [`PaperMean.rel₂`](../../Gauss/PaperMean.lean), [`PaperMean.correction_bound`](../../Gauss/PaperMean.lean) |

## §§5–6 · Theorem 1 and the dissection

| Passage | Lean |
| --- | --- |
| The emended cubic is the norm-one equation in $\mathbb Q(\alpha)$. | [`Cubic.norm_integral`](../../Gauss/PaperClass.lean), [`Cubic.norm_polynomial`](../../Gauss/PaperClass.lean), [`Cubic.norm_one_iff`](../../Gauss/PaperClass.lean) |
| **Theorem 1** for either primitive cube root. The origin is explicitly omitted. Squares and discs are treated both in index coordinates and in $(m,\sqrt3r)$. | [`Products.theorem_one`](../../Gauss/PaperSeries.lean), [`Products.physical_square_limit`](../../Gauss/PaperSeries.lean), [`Products.disc_convergence`](../../Gauss/PaperSeries.lean) |
| Opposite rows, the two weights in the lattice drawing and the period of the partial sums | [`Products.paired_weight`](../../Gauss/PaperSeries.lean), [`Products.double_weight`](../../Gauss/PaperSeries.lean), [`Products.weight_prefix`](../../Gauss/PaperSeries.lean) |
| Column bound, uniform convergence for $s\ge1$, summable majorant and cutoff passage | [`Products.finite_column_bound`](../../Gauss/PaperSeries.lean), [`Products.uniform_complex_column`](../../Gauss/PaperSeries.lean), [`Products.majorant_summable`](../../Gauss/Cutoff.lean), [`Products.truncation_limit`](../../Gauss/Cutoff.lean) |
| Absolute convergence for $s>1$ and the common right limit | [`Products.weighted_summable`](../../Gauss/Absolute.lean), [`Cubic.punctured_limit`](../../Gauss/PaperClass.lean) |
| Euler’s row formula, the middle row and the splitting of the sum | [`Products.euler_row`](../../Gauss/PaperSeries.lean), [`Products.line_zero`](../../Gauss/Products.lean), [`Products.paired_splitting`](../../Gauss/PaperSeries.lean), [`Products.series_splitting`](../../Gauss/PaperSeries.lean) |
| The first series uses ordered partial sums. The Lambert series converges absolutely. | [`Products.harmonic_three`](../../Gauss/PaperSeries.lean), [`Products.harmonic_rows_limit`](../../Gauss/PaperSeries.lean), [`Products.lambert_sum`](../../Gauss/Products.lean), [`Products.lambert_at_nome`](../../Gauss/PaperSeries.lean) |
| **(4)** as a limit and as an equality of real values | [`Products.equation_four`](../../Gauss/PaperProducts.lean), [`Products.equation_four_value`](../../Gauss/PaperSeries.lean) |
| Reciprocity for every $y>0$ and the positive root in **(5)** | [`Products.eta_imaginary`](../../Gauss/PaperProducts.lean), [`Products.gauss_reciprocity`](../../Gauss/PaperProducts.lean), [`Products.equation_five`](../../Gauss/PaperProducts.lean) |
| Jacobi’s expansion, the first five terms and the residue class $k=3j+1$ | [`Products.FiniteCubic.limit_sum`](../../Gauss/Jacobi.lean), [`Products.first_five`](../../Gauss/PaperProducts.lean), [`Products.middle_residue`](../../Gauss/PaperProducts.lean), [`Products.middle_coefficient`](../../Gauss/PaperProducts.lean), [`Products.middle_series`](../../Gauss/PaperProducts.lean) |
| Both twist identities, the individual product factors and the product of the three ratios before specialization | [`Products.twist_quotient`](../../Gauss/PaperProducts.lean), [`Products.twist_factors`](../../Gauss/PaperProducts.lean), [`Products.twist_product`](../../Gauss/PaperProducts.lean), [`Products.product_ratio_general`](../../Gauss/PaperProducts.lean) |
| Specialization, the cubic, the real root and the argument of the logarithm | [`Products.product_ratios`](../../Gauss/PaperProducts.lean), [`Products.cubic_at_nome`](../../Gauss/PaperProducts.lean), [`Products.product_unit`](../../Gauss/Lattice.lean), [`Products.argument_cube`](../../Gauss/PaperProducts.lean) |
| Borwein–Borwein–Garvan comparison, using the product definitions of $b,c$ and $a(u)=b(u)+3c(u^3)$ for $0<u<1$. The equivalence with their double theta series is bibliographic. | [`Products.CubicProducts.ratio`](../../Gauss/PaperCubic.lean), [`Products.CubicProducts.cubic_identity`](../../Gauss/PaperCubic.lean), [`Products.CubicProducts.specialization`](../../Gauss/PaperCubic.lean) |

## §7 · Ideals and the regulator

| Passage | Lean |
| --- | --- |
| **(6)** for $s>1$, both primitive cube roots and the two Dedekind zeta functions. The summands at the origin are explicitly set to zero. | [`Cubic.equation_six_punctured`](../../Gauss/PaperClass.lean), [`Cubic.rational_zeta`](../../Gauss/RationalZeta.lean) |
| The two subsums with $3\mid m$ and with $3\mid m,r$, and their weighted contribution | [`Cubic.third_columns`](../../Gauss/PaperClass.lean), [`Cubic.third_sublattice`](../../Gauss/PaperClass.lean), [`Products.divisible_value`](../../Gauss/Absolute.lean) |
| Reflection, multiplicativity, rotation and cancellation | [`Forms.multiplicative`](../../Gauss/Value.lean), [`Forms.rotate`](../../Gauss/Value.lean), [`Cubic.character_identity`](../../Gauss/IdealCharacter.lean) |
| $T^2=-3$, parity, the formula for rotation and the norm modulo three | [`Cubic.Eisenstein.sqrt_neg_three`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.parity_lattice`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.rotation_coordinates`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.norm_mod_three`](../../Gauss/PaperClass.lean) |
| The even coefficient among $b,a-b,-a$, generators congruent to one and the two signs | [`Cubic.Eisenstein.exactly_one_even`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.odd_generator`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.ideal_surjective`](../../Gauss/EisensteinIdeal.lean), [`Cubic.Eisenstein.toIdeal_eq_iff`](../../Gauss/EisensteinIdeal.lean) |
| Passage to ideals prime to six, with the exponent $r/m$ and the factor two in the series | [`Cubic.Eisenstein.idealEquiv`](../../Gauss/EisensteinIdeal.lean), [`Cubic.Eisenstein.character_exponent`](../../Gauss/PaperClass.lean), [`Cubic.Eisenstein.twoGenerators`](../../Gauss/EisensteinSeries.lean), [`Cubic.Eisenstein.ideal_series`](../../Gauss/EisensteinSeries.lean) |
| Inert and split primes of the quadratic field. The character is trivial at a split prime exactly in the case $p=m^2+27b^2$. | [`Cubic.Eisenstein.inert_prime`](../../Gauss/EisensteinFactors.lean), [`Cubic.Eisenstein.split_primes`](../../Gauss/EisensteinFactors.lean), [`Cubic.Eisenstein.χ_toIdeal_eq_one`](../../Gauss/EisensteinSeries.lean), [`Cubic.Eisenstein.local_character`](../../Gauss/CharacterFactor.lean) |
| Cubing in the inert case, representation at a split prime, Gauss’s criterion and the root counts | [`Cubic.cubing_bijective`](../../Gauss/PaperClass.lean), [`Cubic.split_rep`](../../Gauss/CubicCriterion.lean), [`Cubic.cubic_iff`](../../Gauss/FullCriterion.lean), [`Cubic.split_root_count`](../../Gauss/PaperClass.lean) |
| The power basis, Eisenstein equations, full ring of integers and discriminant | [`Cubic.discr_rational`](../../Gauss/CubicField.lean), [`Cubic.cubic_eisenstein`](../../Gauss/CubicField.lean), [`Cubic.shifted_eisenstein`](../../Gauss/CubicField.lean), [`Cubic.adjoin_a`](../../Gauss/CubicField.lean), [`Cubic.disc`](../../Gauss/CubicField.lean) |
| Total ramification over two and three, local comparison and the Euler product | [`Cubic.factor_two`](../../Gauss/CubicClass.lean), [`Cubic.factor_three`](../../Gauss/CubicClass.lean), [`Cubic.localK_eq`](../../Gauss/CubicLocal.lean), [`Cubic.ideal_quotient`](../../Gauss/ZetaIdentity.lean) |
| Minkowski bound, prime above two and class number | [`Cubic.minkowski_value`](../../Gauss/PaperClass.lean), [`Cubic.minkowski_lt_three`](../../Gauss/CubicClass.lean), [`Cubic.above_two`](../../Gauss/CubicLocal.lean), [`Cubic.class_one`](../../Gauss/ClassFormula.lean) |
| Ellipse count with and without the origin and the right limit of $(s-1)Z(s)$ | [`Ellipse.ellipse_count`](../../Gauss/EllipseCount.lean), [`Ellipse.punctured_count`](../../Gauss/EllipseCount.lean), [`Ellipse.residue_from_count`](../../Gauss/EllipseCount.lean) |
| Value and derivative of the coefficient at one and the resulting column term | [`Cubic.correction_zero`](../../Gauss/PaperClass.lean), [`Cubic.correction_derivative`](../../Gauss/PaperClass.lean), [`Cubic.correction_limit`](../../Gauss/PaperClass.lean) |
| Signature, torsion, residue constant and the class number formula as a right limit | [`Cubic.signature`](../../Gauss/ClassFormula.lean), [`Cubic.torsion_two`](../../Gauss/ClassFormula.lean), [`Cubic.residue`](../../Gauss/ClassFormula.lean), [`Cubic.class_limit`](../../Gauss/ClassFormula.lean), [`Cubic.quotient_limit`](../../Gauss/ClassFormula.lean) |
| The regulator from the series, then generation modulo torsion | [`Cubic.regulator_from_lattice`](../../Gauss/SectionSeven.lean), [`Cubic.regulator_by_series`](../../Gauss/SectionSeven.lean), [`Cubic.fundamental_by_series`](../../Gauss/SectionSeven.lean) |
| Weighting $m$ instead of $r$, before and after passage to the limit | [`Cubic.other_index`](../../Gauss/PaperClass.lean), [`Cubic.other_index_limit`](../../Gauss/PaperClass.lean) |

The [dependency audit](../../checks/gauss/Audit.lean) checks that the proof of fundamentality uses the ideal character, the ellipse count, (6) and the class number formula. It excludes the separate classification of units. All limits at one in the paper are taken through real $s>1$.

## §8 · Proposition 2 and the figure

| Passage | Lean |
| --- | --- |
| Mean of the three corrections and the exact midpoint criterion. On the same row of powers the first reversal is at 14. | [`Correction.mean_correction`](../../Gauss/Correction.lean), [`PaperMean.midpoint_test`](../../Gauss/PaperMean.lean), [`PaperMean.midpoint_estimates`](../../Gauss/PaperMean.lean), [`PaperMean.first_reversal`](../../Gauss/PaperMean.lean) |
| An actual unit of $\mathbb Z[\nu]$ determines a unique table of inverse powers. For $j>0$, $D=1$, $F(t)=\eta^j$ and all three coefficients are positive. | [`PaperPowers.canonical_table`](../../Gauss/PaperPowers.lean), [`PaperPowers.inverse_transfer`](../../Gauss/PaperRows.lean), [`PaperPowers.all_rows`](../../Gauss/PaperRows.lean) |
| **Proposition 2**, including the exact real curve, both absolute limsups, equality and the optimal coefficient on each progression $j=mk+N$, $m>0$ | [`PaperPowers.proposition_two_sharp`](../../Gauss/PaperSharp.lean) |
| The three corrections on the input triples and the normalization $\eta^{9j/2}/\nu$ | [`PaperPowers.corrected`](../../Gauss/PaperRows.lean), [`PaperPowers.scaled`](../../Gauss/PaperRows.lean), [`PaperPowers.normalization`](../../Gauss/PaperRows.lean) |
| The nonreal embedding, the rotated phase and the three exact identities | [`PaperPowers.sigma_root`](../../Gauss/PaperPolar.lean), [`PaperPowers.sigma_injective`](../../Gauss/PaperPolar.lean), [`PaperPowers.polar_coordinates`](../../Gauss/PaperPolar.lean), [`PaperPowers.identities`](../../Gauss/PaperPolar.lean) |
| One neighborhood and one constant for all angles in the four remainder estimates. Transfer to actual rows. | [`PaperPowers.uniform_errors`](../../Gauss/PaperUniform.lean), [`PaperPowers.normalized_errors`](../../Gauss/PaperPolar.lean), [`PaperPowers.uniform_powers`](../../Gauss/PaperPolar.lean) |
| No positive power has real conjugate. Density on each progression and the two extrema | [`Phase.real_conjugate`](../../Gauss/Phase.lean), [`Phase.power_nonreal`](../../Gauss/Phase.lean), [`PaperPowers.angle_clusters`](../../Gauss/PaperPolar.lean), [`PaperPowers.absolute_limsups`](../../Gauss/PaperPowers.lean) |
| Rotation, the harmonic coefficients, amplitude and a maximum contributing at least half the amplitude | [`PaperPowers.cycle`](../../Gauss/PaperHarmonics.lean), [`PaperPowers.curve_eq`](../../Gauss/PaperHarmonics.lean), [`PaperPowers.amplitude`](../../Gauss/PaperHarmonics.lean), [`PaperPowers.nearest_peak`](../../Gauss/PaperSharp.lean) |
| The weighted limsup is the maximum of the absolute profile. The linear inequality is strict for unequal weights. | [`PaperPowers.weighted`](../../Gauss/PaperPowers.lean), [`PaperPowers.phasor_zero_iff`](../../Gauss/PaperSharp.lean), [`PaperPowers.strict_penalty`](../../Gauss/PaperSharp.lean) |
| The perturbation with profile $2\sqrt3(4x^3-3x-3rx)$ rules out any larger slope even arbitrarily close to equal weights. | [`PaperPowers.tangent_family`](../../Gauss/PaperSharp.lean), [`PaperPowers.local_sharp`](../../Gauss/PaperSharp.lean), [`PaperPowers.sharp_linear`](../../Gauss/PaperSharp.lean) |
| Last figure. The two axes, the lines of equal absolute error and the highlighted arcs | [`PaperPowers.horizontal`](../../Gauss/PaperFigure.lean), [`PaperPowers.vertical`](../../Gauss/PaperFigure.lean), [`PaperPowers.equal_error_lines`](../../Gauss/PaperFigure.lean), [`PaperPowers.heavy_arcs`](../../Gauss/PaperFigure.lean) |
| The curve misses the origin. Both ratios of the unscaled absolute errors exceed every fixed bound infinitely often. | [`PaperPowers.diagonal`](../../Gauss/PaperHarmonics.lean), [`PaperPowers.relative_gains`](../../Gauss/PaperPowers.lean) |

Run `make replay-gauss` at the repository root. This checks all local declarations for unexpected axioms and replays them in a fresh kernel environment starting from mathlib. The comparison of prose with theorem statements is a separate mathematical reading.
