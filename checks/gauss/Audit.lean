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
  if nModules != 63 then throwError "Expected the Gauss umbrella and 62 components, got {nModules} modules"
  if nTheorems == 0 then throwError "No theorems found"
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
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run route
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

#print axioms Gauss.Cubic.adjoin_a
#print axioms Gauss.Cubic.basis_dim
#print axioms Gauss.Cubic.disc
#print axioms Gauss.Cubic.signature
#print axioms Gauss.Cubic.torsion_two
#print axioms Gauss.Cubic.above_two
#print axioms Gauss.Cubic.above_three
#print axioms Gauss.Cubic.class_one
#print axioms Gauss.Cubic.split_rep
#print axioms Gauss.Cubic.cubic_iff
#print axioms Gauss.Cubic.Eisenstein.idealEquiv
#print axioms Gauss.Cubic.Eisenstein.idealEquiv_norm
#print axioms Gauss.Cubic.Eisenstein.χ_support
#print axioms Gauss.Cubic.Eisenstein.χ_cube
#print axioms Gauss.Cubic.Eisenstein.χ_toIdeal_eq_one
#print axioms Gauss.Cubic.Eisenstein.χ_at_seven
#print axioms Gauss.Cubic.Eisenstein.ideal_series
#print axioms Gauss.Cubic.Eisenstein.inert_prime
#print axioms Gauss.Cubic.Eisenstein.split_primes
#print axioms Gauss.Cubic.Eisenstein.local_character
#print axioms Gauss.Cubic.localK_eq
#print axioms Gauss.Cubic.ideal_quotient
#print axioms Gauss.Cubic.equation_six
#print axioms Gauss.Cubic.equation_six_fields
#print axioms Gauss.Ellipse.ellipse_count
#print axioms Gauss.Ellipse.residue_from_count
#print axioms Gauss.Cubic.class_limit
#print axioms Gauss.Cubic.quotient_limit
#print axioms Gauss.Cubic.regulator_from_lattice
#print axioms Gauss.Cubic.regulator_by_series
#print axioms Gauss.Cubic.fundamental_by_series
#print axioms Gauss.Cubic.regulator_by_units
