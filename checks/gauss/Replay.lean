import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of Gauss into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Gauss}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Gauss).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`Gauss.Descent.descent,
      `Gauss.Bearings.twelve_fractions,
      `Gauss.Correction.gauss,
      `Gauss.SmallRows.integer_estimates,
      `Gauss.Products.gauss,
      `Gauss.Products.ordinate_eq,
      `Gauss.Products.plate_square,
      `Gauss.Products.plate_disc,
      `Gauss.Products.plate_labels,
      `Gauss.Products.paired_prefix,
      `Gauss.Products.symmetric_limit,
      `Gauss.Products.disc_limit,
      `Gauss.Products.square_limit,
      `Gauss.Products.complex_right_value,
      `Gauss.Forms.swap_limit,
      `Gauss.Cubic.adjoin_a,
      `Gauss.Cubic.basis_dim,
      `Gauss.Cubic.disc,
      `Gauss.Cubic.signature,
      `Gauss.Cubic.torsion_two,
      `Gauss.Cubic.above_two,
      `Gauss.Cubic.above_three,
      `Gauss.Cubic.class_one,
      `Gauss.Cubic.split_rep,
      `Gauss.Cubic.cubic_iff,
      `Gauss.Cubic.Eisenstein.idealEquiv,
      `Gauss.Cubic.Eisenstein.idealEquiv_norm,
      `Gauss.Cubic.Eisenstein.χ_support,
      `Gauss.Cubic.Eisenstein.χ_cube,
      `Gauss.Cubic.Eisenstein.χ_toIdeal_eq_one,
      `Gauss.Cubic.Eisenstein.χ_at_seven,
      `Gauss.Cubic.Eisenstein.ideal_series,
      `Gauss.Cubic.Eisenstein.inert_prime,
      `Gauss.Cubic.Eisenstein.split_primes,
      `Gauss.Cubic.Eisenstein.local_character,
      `Gauss.Cubic.localK_eq,
      `Gauss.Cubic.ideal_quotient,
      `Gauss.Products.Theta.b_product,
      `Gauss.Products.Theta.b_difference,
      `Gauss.Products.Theta.a_product,
      `Gauss.Products.Theta.c_product,
      `Gauss.Products.Theta.cubic_series,
      `Gauss.Products.Theta.specialization,
      `Gauss.Continuation.difference_bound,
      `Gauss.Continuation.difference_sum,
      `Gauss.Continuation.continued_analytic,
      `Gauss.Continuation.equation_six,
      `Gauss.Continuation.weighted_one,
      `Gauss.Continuation.other_index,
      `Gauss.Continuation.other_one,
      `Gauss.Continuation.Kext_eq,
      `Gauss.Continuation.Kext_pole,
      `Gauss.Continuation.dedekind_residue,
      `Gauss.Continuation.Zext_eq,
      `Gauss.Continuation.Zext_meromorphic,
      `Gauss.Continuation.Zext_pole,
      `Gauss.Cubic.equation_six,
      `Gauss.Cubic.equation_six_fields,
      `Gauss.Ellipse.ellipse_count,
      `Gauss.Ellipse.residue_from_count,
      `Gauss.Cubic.class_limit,
      `Gauss.Cubic.quotient_limit,
      `Gauss.Cubic.regulator_from_lattice,
      `Gauss.Cubic.regulator_by_series,
      `Gauss.Cubic.fundamental_by_series,
      `Gauss.Cubic.regulator_by_units,
      `Gauss.Units.classification,
      `Gauss.Comparisons.comparison,
      `Gauss.Bridge.positive_row,
      `Gauss.Bridge.error_curve,
      `Gauss.Bridge.integer_limits,
      `Gauss.WeightLimit.optimal_weights,
      `Gauss.Bridge.reversals,
      `Gauss.PaperOpening.field_norm,
      `Gauss.PaperOpening.half_step,
      `Gauss.PaperOpening.counterexample,
      `Gauss.PaperOpening.first_41,
      `Gauss.PaperOpening.first_two,
      `Gauss.PaperOpening.table_powers,
      `Gauss.TableOrbit.substitution_mul,
      `Gauss.TableOrbit.substitution_norm,
      `Gauss.TableOrbit.specialization,
      `Gauss.TableOrbit.difference_value,
      `Gauss.TableOrbit.table_directions,
      `Gauss.TableOrbit.fourth_row,
      `Gauss.TableOrbit.successive_quotients,
      `Gauss.TableOrbit.invariant,
      `Gauss.TableOrbit.recover_fourth,
      `Gauss.TableOrbit.one_orbit,
      `Gauss.Cubic.classification_by_series,
      `Gauss.PaperOpening.column,
      `Gauss.PaperOpening.decimal_columns,
      `Gauss.PaperMean.equation_two,
      `Gauss.PaperMean.leading_terms,
      `Gauss.PaperMean.equation_three,
      `Gauss.PaperMean.first_reversal,
      `Gauss.Products.theorem_one,
      `Gauss.Products.uniform_complex_column,
      `Gauss.Products.equation_four_value,
      `Gauss.Products.gauss_reciprocity,
      `Gauss.Products.equation_five,
      `Gauss.Products.product_ratio_general,
      `Gauss.Products.CubicProducts.cubic_identity,
      `Gauss.Products.CubicProducts.specialization,
      `Gauss.Cubic.norm_one_iff,
      `Gauss.Cubic.equation_six_punctured,
      `Gauss.Cubic.Eisenstein.exactly_one_even,
      `Gauss.Cubic.split_root_count,
      `Gauss.Cubic.other_index_limit,
      `Gauss.PaperPowers.canonical_table,
      `Gauss.PaperPowers.identities,
      `Gauss.PaperPowers.uniform_powers,
      `Gauss.PaperPowers.proposition_two,
      `Gauss.PaperPowers.horizontal,
      `Gauss.PaperPowers.vertical,
      `Gauss.PaperPowers.local_sharp,
      `Gauss.PaperPowers.sharp_linear,
      `Gauss.PaperPowers.proposition_two_sharp] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  -- Private match equations from distinct modules can share a user name.
  -- Keep the checked kernel environment and start a fresh name index for
  -- each module, just as when compiling the files one at a time.
  let mut dst := base
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Gauss).isPrefixOf mod then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        if (dst.toKernelEnv.find? ci.name).isNone then batch := batch.insert ci.name ci
      dst ← Lean.Environment.replay batch (.ofKernelEnv dst.toKernelEnv)
  for (name, _) in cs do
    unless (dst.toKernelEnv.find? name).isSome do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
