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
      `Gauss.Bridge.reversals] do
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
