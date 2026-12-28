import Gauss
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean checks/gauss/Audit.lean` after `lake build Gauss`.
The first check follows the kernel dependencies of every declaration
in every Gauss module, including private helpers and generated declarations.
The remaining commands display individual dependencies for selected results.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut nModules := 0
  let mut nTheorems := 0
  for moduleName in env.header.moduleNames, modData in env.header.moduleData do
    if (`Gauss).isPrefixOf moduleName then
      nModules := nModules + 1
      let mut count := 0
      for c in modData.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        unless roots.contains c.name do
          roots := roots.insert c.name
          if let .thmInfo _ := c then count := count + 1
      nTheorems := nTheorems + count
      if moduleName != `Gauss then logInfo m!"{moduleName}    {count} theorem declarations"
  if nModules != 93 then throwError "Expected the Gauss umbrella and 92 components, got {nModules} modules"
  if nTheorems == 0 then throwError "No theorems found"
  -- Every declaration linked in the paper's guide must be defined in
  -- the named module. The mathematical comparison is made by the reader.
  let guide : String := include_str "../../papers/gauss-cubic-units/PROOFS.md"
  let mut checked := 0
  for link in (guide.splitOn "[`").drop 1 do
    let label :: url :: _ := link.splitOn "`](" | throwError "Malformed proof link"
    let name := (`Gauss).append label.toName
    unless roots.contains name do throwError "Missing declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "No module for {name}"
    let source := (env.header.moduleNames[idx.toNat]!).toString.replace "." "/"
    unless url.startsWith s!"../../{source}.lean)" do throwError "Wrong source for {name}"
    checked := checked + 1
  if checked = 0 then throwError "No declarations linked in the paper guide"
  logInfo m!"Verified {checked} links to declarations in their defining modules."
  -- Check that the proof of fundamentality actually passes through
  -- the character, (6), the ellipse count and the class number formula.
  let (_, route) := ((CollectAxioms.collect `Gauss.Cubic.fundamental_by_series).run env).run {}
  for n in [`Gauss.Cubic.regulator_by_series, `Gauss.Cubic.equation_six,
      `Gauss.Cubic.Eisenstein.ideal_series, `Gauss.Cubic.ideal_quotient,
      `Gauss.Cubic.Eisenstein.local_character, `Gauss.Cubic.localK_eq,
      `Gauss.Cubic.split_rep, `Gauss.Cubic.class_one, `Gauss.Cubic.disc,
      `Gauss.Ellipse.residue_from_count, `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT,
      `Gauss.Products.complex_right_value] do
    unless route.visited.contains n do throwError "Missing dependency in the proof of §7: {n}"
  for n in [`Gauss.Cubic.regulator_by_units, `Gauss.Cubic.units_eq_power_or_neg_power,
      `Gauss.Units.classification] do
    if route.visited.contains n then throwError "Unexpected use of the unit classification: {n}"
  logInfo "The §7 proof uses the ideal character and class number formula independently of the unit classification."
  -- Keep the proof of the complete orbit independent of reduction to
  -- a fundamental interval. Both directions use the manuscript ordering.
  let (_, orbit) := ((CollectAxioms.collect `Gauss.TableOrbit.one_orbit).run env).run {}
  for n in [`Gauss.TableOrbit.T_power, `Gauss.Cubic.classification_by_series,
      `Gauss.Cubic.fundamental_by_series, `Gauss.Cubic.regulator_by_series] do
    unless orbit.visited.contains n do throwError "Missing dependency in the orbit proof: {n}"
  for n in [`Gauss.Units.classification, `Gauss.Units.reduced,
      `Gauss.Cubic.units_eq_power_or_neg_power, `Gauss.Cubic.regulator_by_units] do
    if orbit.visited.contains n then throwError "Unexpected use of elementary reduction: {n}"
  logInfo "The single orbit of the substitution follows from the regulator computed by the lattice sum."
  let (_, theta) := ((CollectAxioms.collect `Gauss.Products.Theta.specialization).run env).run {}
  for n in [`Gauss.Products.Theta.finite_b, `Gauss.Products.Theta.finite_sum_limit,
      `Gauss.Products.Theta.b_product, `Gauss.Products.Theta.a_product,
      `Gauss.Products.Theta.c_product] do
    unless theta.visited.contains n do throwError "Missing theta-series dependency: {n}"
  let (_, pole) := ((CollectAxioms.collect `Gauss.Continuation.dedekind_residue).run env).run {}
  for n in [`Gauss.Continuation.continued_analytic, `Gauss.Continuation.Kext_eq,
      `Gauss.Continuation.residue_circle, `Gauss.Cubic.regulator_by_series,
      `Gauss.Cubic.equation_six, `Gauss.Cubic.ideal_quotient] do
    unless pole.visited.contains n do throwError "Missing complex residue dependency: {n}"
  for n in [`Gauss.Cubic.regulator_by_units, `Gauss.Cubic.units_eq_power_or_neg_power,
      `Gauss.Units.classification] do
    if pole.visited.contains n then throwError "Unexpected use of the unit classification: {n}"
  logInfo "Verified the theta-series specialization and the analytic route to the logarithmic residue."
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run route
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations including {nTheorems} theorem declarations."
  logInfo m!"Imported {nModules-1} component modules and the Gauss umbrella."
  logInfo m!"Axioms {state.axioms}"

#print axioms Gauss.PaperOpening.half_step
#print axioms Gauss.PaperOpening.counterexample
#print axioms Gauss.PaperOpening.column
#print axioms Gauss.TableOrbit.substitution_mul
#print axioms Gauss.TableOrbit.substitution_norm
#print axioms Gauss.TableOrbit.specialization
#print axioms Gauss.TableOrbit.difference_value
#print axioms Gauss.TableOrbit.table_directions
#print axioms Gauss.TableOrbit.fourth_row
#print axioms Gauss.TableOrbit.successive_quotients
#print axioms Gauss.TableOrbit.invariant
#print axioms Gauss.TableOrbit.recover_fourth
#print axioms Gauss.TableOrbit.one_orbit
#print axioms Gauss.Cubic.classification_by_series
#print axioms Gauss.PaperMean.equation_two
#print axioms Gauss.PaperMean.equation_three
#print axioms Gauss.Products.theorem_one
#print axioms Gauss.Products.ordinate_eq
#print axioms Gauss.Products.plate_square
#print axioms Gauss.Products.plate_disc
#print axioms Gauss.Products.plate_labels
#print axioms Gauss.Products.paired_prefix
#print axioms Gauss.Products.equation_four_value
#print axioms Gauss.Products.equation_five
#print axioms Gauss.Products.CubicProducts.cubic_identity
#print axioms Gauss.Products.Theta.b_product
#print axioms Gauss.Products.Theta.b_difference
#print axioms Gauss.Products.Theta.a_product
#print axioms Gauss.Products.Theta.c_product
#print axioms Gauss.Products.Theta.cubic_series
#print axioms Gauss.Products.Theta.specialization
#print axioms Gauss.Continuation.difference_bound
#print axioms Gauss.Continuation.difference_sum
#print axioms Gauss.Continuation.continued_analytic
#print axioms Gauss.Continuation.equation_six
#print axioms Gauss.Continuation.weighted_one
#print axioms Gauss.Continuation.other_index
#print axioms Gauss.Continuation.other_one
#print axioms Gauss.Continuation.Kext_eq
#print axioms Gauss.Continuation.Kext_pole
#print axioms Gauss.Continuation.dedekind_residue
#print axioms Gauss.Continuation.Zext_eq
#print axioms Gauss.Continuation.Zext_meromorphic
#print axioms Gauss.Continuation.Zext_pole
#print axioms Gauss.Cubic.equation_six_punctured
#print axioms Gauss.Cubic.fundamental_by_series
#print axioms Gauss.Cubic.other_index_limit
#print axioms Gauss.PaperMean.first_reversal
#print axioms Gauss.PaperPowers.uniform_powers
#print axioms Gauss.PaperPowers.proposition_two_sharp
#print axioms Gauss.PaperPowers.relative_gains
