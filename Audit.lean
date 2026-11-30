import MOResearchNotes
import Lean.Util.CollectAxioms

/-! Fail if a named theorem depends on any axiom outside the three standard
ones below. This includes proof placeholders and unchecked native evaluation. -/
open Lean Elab Command

elab "audit_theorem " decl:ident : command => do
  let name := decl.getId
  unless (← getEnv).contains name do
    throwError "unknown declaration {name}"
  let axioms ← collectAxioms name
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "{name} uses the unexpected axiom {ax}"
  logInfo m!"{name}: {axioms}"

audit_theorem MOResearchNotes.OscillatoryIntegrals.oscillatory_integrals
audit_theorem MOResearchNotes.SunConjecture.sun
audit_theorem MOResearchNotes.SunSpectrum.sawin
audit_theorem MOResearchNotes.Jacobsthal.evaluation
audit_theorem MOResearchNotes.SunNonvanishing.determinant_nonzero
audit_theorem MOResearchNotes.PermutationEquation.symmetric_group_counterexample
audit_theorem MOResearchNotes.ExtremalBases.classification
audit_theorem MOResearchNotes.ExtremalBases.witness_count
audit_theorem MOResearchNotes.ExtremalBases.sharp_witness_count
audit_theorem MOResearchNotes.DigitalFixedPoints.classification
audit_theorem MOResearchNotes.PlanarGraphSquare.counterexample
audit_theorem MOResearchNotes.PlanarGraphSquare.diameter_at_most_two
audit_theorem MOResearchNotes.PlanarGraphSquare.drawing_disjoint
audit_theorem MOResearchNotes.PlanarGraphSquare.drawing_incident
audit_theorem MOResearchNotes.ParabolaIncidence.actual_crossings
audit_theorem MOResearchNotes.ParabolaIncidence.actual_error
audit_theorem MOResearchNotes.ParabolaAsymptotic.intersection_asymptotic
audit_theorem MOResearchNotes.ParabolaPowerSaving.elementary_power_saving
audit_theorem MOResearchNotes.ParabolaDefectLower.logarithmic_lower
audit_theorem MOResearchNotes.CheckerboardEmbedding.family_counts
audit_theorem MOResearchNotes.CheckerboardEmbedding.family_cycles
audit_theorem MOResearchNotes.CheckerboardEmbedding.connected_family
audit_theorem MOResearchNotes.CheckerboardEmbedding.euler_characteristic
audit_theorem MOResearchNotes.CheckerboardEmbedding.directed_edges_unique
audit_theorem MOResearchNotes.TurningHull.hull_area
audit_theorem MOResearchNotes.TurningHull.first_variation
audit_theorem MOResearchNotes.CircleSupport.shoelace_edge_support
audit_theorem MOResearchNotes.TurningGapLengths.canonical_derivative
audit_theorem MOResearchNotes.TurningGapLengths.countable_chord_expansion
audit_theorem MOResearchNotes.TurningGapLengths.quadratic_coefficient
audit_theorem MOResearchNotes.CompactTurningHull.compact_expansion
