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
  if nModules != 41 then throwError "Expected the Gauss umbrella and 40 components, got {nModules} modules"
  if nTheorems == 0 then throwError "No theorems found"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations including {nTheorems} theorem declarations."
  logInfo m!"Imported {nModules-1} component modules and the Gauss umbrella."
  logInfo m!"Axioms {state.axioms}"

#print axioms Gauss.Descent.adjoint_pair
#print axioms Gauss.Descent.descent
#print axioms Gauss.Optimal.content_dvd
#print axioms Gauss.Optimal.affine_lattice
#print axioms Gauss.Optimal.centered_descent
#print axioms Gauss.Units.classification
#print axioms Gauss.FortyOne.certificate
#print axioms Gauss.FortyOne.no_prime_power
#print axioms Gauss.FortyOne.fundamental
#print axioms Gauss.FortyOne.classification
#print axioms Gauss.Ledger.entire_run
#print axioms Gauss.Ledger.enclosure
#print axioms Gauss.Ledger.fork
#print axioms Gauss.Checks.side_note
#print axioms Gauss.Checks.nine_powers
#print axioms Gauss.Checks.late_collision
#print axioms Gauss.Gap.rigidity_of_growth
#print axioms Gauss.Gap.endpoint
#print axioms Gauss.Ending.ending
#print axioms Gauss.Ending.last_unique
#print axioms Gauss.Ending.reconstruction
#print axioms Gauss.Ending.row29
#print axioms Gauss.Correction.gauss
#print axioms Gauss.Correction.mean_correction
#print axioms Gauss.Correction.cubed_ratio
#print axioms Gauss.Correction.uncorrected
#print axioms Gauss.Correction.one_sided
#print axioms Gauss.Correction.averaged
#print axioms Gauss.Correction.rescaled
#print axioms Gauss.Correction.sharp_interval
#print axioms Gauss.Correction.Coordinates.cubed
#print axioms Gauss.Correction.Coordinates.marginal
#print axioms Gauss.Optimal.minimax_eq
#print axioms Gauss.Phase.irrational_phase
#print axioms Gauss.Phase.dense_phases
#print axioms Gauss.Limit.power_coordinates
#print axioms Gauss.Limit.along_powers
#print axioms Gauss.Products.jacobi
#print axioms Gauss.Products.reciprocal
#print axioms Gauss.Products.product_unit
#print axioms Gauss.Products.symmetric_limit
#print axioms Gauss.Products.gauss
#print axioms Gauss.Harmonic.sharp_phase
#print axioms Gauss.Brouillons.expansions
#print axioms Gauss.Brouillons.sum_remainders
#print axioms Gauss.Bearings.braces
#print axioms Gauss.Bearings.restart
#print axioms Gauss.Bearings.twelve_fractions
#print axioms Gauss.Bearings.ell_test
#print axioms Gauss.Products.truncation_limit
#print axioms Gauss.Products.disc_limit
#print axioms Gauss.Products.square_limit
#print axioms Gauss.Products.absolute_summable
#print axioms Gauss.Products.complex_right_value
#print axioms Gauss.Products.swapped_value
#print axioms Gauss.Products.divisible_value
#print axioms Gauss.Forms.incidence
#print axioms Gauss.Forms.diagonal
#print axioms Gauss.Forms.shapes
#print axioms Gauss.Forms.theta_split
#print axioms Gauss.Reconstruction.two_readings
#print axioms Gauss.Reconstruction.restored
#print axioms Gauss.Reconstruction.sharp
#print axioms Gauss.Reconstruction.four_to_seventy_two
#print axioms Gauss.Reconstruction.seventy_two_to_one
#print axioms Gauss.Reconstruction.late_rows
#print axioms Gauss.Reconstruction.contracted
#print axioms Gauss.Reconstruction.contracting_two
#print axioms Gauss.Reconstruction.additional_readings
#print axioms Gauss.Reconstruction.Printed.two_readings
#print axioms Gauss.Reconstruction.Printed.exists_reading
#print axioms Gauss.Reconstruction.Printed.through_thirty
#print axioms Gauss.Bridge.integer_limits
#print axioms Gauss.Bridge.reversals
#print axioms Gauss.SmallRows.integer_estimates
#print axioms Gauss.FiniteRows.finite_interval
#print axioms Gauss.FiniteRows.finite_optimum
#print axioms Gauss.FiniteRows.cube_coefficients
#print axioms Gauss.FiniteRows.cubeC_ne
#print axioms Gauss.WeightLimit.maximum
#print axioms Gauss.WeightLimit.optimal_weights
#print axioms Gauss.WeightLimit.stronger_weights
#print axioms Gauss.Comparisons.wins_iff
#print axioms Gauss.Comparisons.comparison
#print axioms Gauss.Comparisons.factored
#print axioms Gauss.Products.unweighted_residue
#print axioms Gauss.Forms.swap_limit
#print axioms Gauss.Forms.third_limit
#print axioms Gauss.Forms.difference_limit
#print axioms Gauss.Forms.multiplicative
#print axioms Gauss.Forms.rotate
#print axioms Gauss.Comparisons.repeated_factor
#print axioms Gauss.Bridge.unit_coefficients
#print axioms Gauss.Bridge.positive_row
#print axioms Gauss.Bridge.error_curve
