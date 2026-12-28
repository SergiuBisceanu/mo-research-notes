import BrownianGeometry
import Lean.Util.CollectAxioms

#print axioms BrownianGeometry.Jordan.signed_count
#print axioms BrownianGeometry.Jordan.riemann_mapping
#print axioms BrownianGeometry.Jordan.unique_disk_match
#print axioms BrownianGeometry.Jordan.three_exits
#print axioms BrownianGeometry.Jordan.probability_triangle
#print axioms BrownianGeometry.Jordan.crossing_bijection
#print axioms BrownianGeometry.Jordan.MarkedMap.holomorphic
#print axioms BrownianGeometry.Jordan.closed_comparison
#print axioms BrownianGeometry.StripFunction.image_exit_law
#print axioms BrownianGeometry.StripFunction.ranked_data
#print axioms BrownianGeometry.PlanarMotion.jordan_concentrates
#print axioms BrownianGeometry.Jordan.face_decompositions
#print axioms BrownianGeometry.PlanarMotion.jordan_crossing_map
#print axioms BrownianGeometry.angular_mean
#print axioms BrownianGeometry.PlanarMotion.step
#print axioms BrownianGeometry.strong_markov_real
#print axioms BrownianGeometry.PlanarMotion.sample_exit
#print axioms BrownianGeometry.PlanarMotion.mean_position
#print axioms BrownianGeometry.PlanarMotion.points_polar
#print axioms BrownianGeometry.PlanarMotion.exit_noAtoms
#print axioms BrownianGeometry.PlanarMotion.strip_circle
#print axioms BrownianGeometry.PlanarMotion.arc_smooth
#print axioms BrownianGeometry.chord_height
#print axioms BrownianGeometry.height_fderiv
#print axioms BrownianGeometry.BandGeometry.both_walls
#print axioms BrownianGeometry.StripProfile.bijective
#print axioms BrownianGeometry.ExitChart.BoundaryMatch.three_exits_of_strip
#print axioms BrownianGeometry.ExitChart.bijective
#print axioms BrownianGeometry.ExitChart.holomorphic_F

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`BrownianGeometry).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`BrownianGeometry.Jordan.signed_count,
      `BrownianGeometry.Jordan.riemann_mapping,
      `BrownianGeometry.Jordan.unique_disk_match,
      `BrownianGeometry.Jordan.three_exits,
      `BrownianGeometry.Jordan.probability_triangle,
      `BrownianGeometry.Jordan.crossing_bijection,
      `BrownianGeometry.Jordan.MarkedMap.holomorphic,
      `BrownianGeometry.Jordan.closed_comparison,
      `BrownianGeometry.StripFunction.image_exit_law,
      `BrownianGeometry.StripFunction.ranked_data,
      `BrownianGeometry.PlanarMotion.jordan_concentrates,
      `BrownianGeometry.Jordan.face_decompositions,
      `BrownianGeometry.PlanarMotion.jordan_crossing_map,
      `BrownianGeometry.angular_mean,
      `BrownianGeometry.PlanarMotion.step,
      `BrownianGeometry.strong_markov_real,
      `BrownianGeometry.PlanarMotion.sample_exit,
      `BrownianGeometry.PlanarMotion.mean_position,
      `BrownianGeometry.PlanarMotion.points_polar,
      `BrownianGeometry.PlanarMotion.exit_noAtoms,
      `BrownianGeometry.PlanarMotion.strip_circle,
      `BrownianGeometry.PlanarMotion.arc_smooth,
      `BrownianGeometry.chord_height,
      `BrownianGeometry.height_fderiv,
      `BrownianGeometry.BandGeometry.both_walls,
      `BrownianGeometry.StripProfile.bijective,
      `BrownianGeometry.ExitChart.BoundaryMatch.three_exits_of_strip,
      `BrownianGeometry.ExitChart.bijective,
      `BrownianGeometry.ExitChart.holomorphic_F] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"

/- Trace the two results for which the source process is essential. -/
run_cmd do
  let env ← getEnv
  let (_, arc) := ((CollectAxioms.collect `BrownianGeometry.PlanarMotion.arc_smooth).run env).run {}
  for k in [`BrownianGeometry.strong_markov_real, `BrownianGeometry.PlanarMotion.payoff_restart,
      `BrownianGeometry.PlanarMotion.uniform_hit, `BrownianGeometry.contDiffOn_of_circleAverage] do
    unless arc.visited.contains k do
      throwError "Missing dependency {k} in the first-coordinate proof"
  let (_, step) := ((CollectAxioms.collect `BrownianGeometry.PlanarMotion.strip_circle).run env).run {}
  for k in [`BrownianGeometry.strong_markov_real, `BrownianGeometry.PlanarMotion.points_polar,
      `BrownianGeometry.PlanarMotion.step, `BrownianGeometry.PlanarMotion.sample_exit,
      `BrownianGeometry.SourceWalk.circle_moment, `BrownianGeometry.uniform_of_positive_modes] do
    unless step.visited.contains k do
      throwError "Missing dependency {k} in the first target-circle proof"
  logInfo "Verified the first coordinate and the target-circle proof."

/- Inspect the proof term of the disk theorem itself. Separate successful
compilation of intermediate results would not establish their use here. -/
run_cmd do
  let env ← getEnv
  let (_, trace) := ((CollectAxioms.collect `BrownianGeometry.Jordan.riemann_mapping).run env).run {}
  let required := [`BrownianGeometry.strong_markov_real,
      `BrownianGeometry.PlanarMotion.uniform_hit,
      `BrownianGeometry.PlanarMotion.sample_exit,
      `BrownianGeometry.PlanarMotion.points_polar,
      `BrownianGeometry.PlanarMotion.arc_smooth,
      `BrownianGeometry.PlanarMotion.direction_exchange,
      `BrownianGeometry.PlanarMotion.projected_regression,
      `BrownianGeometry.PlanarMotion.crossing_disintegrate,
      `BrownianGeometry.Edge.sweep_integral,
      `BrownianGeometry.PlanarMotion.crossing_stable,
      `BrownianGeometry.Walk.turn_cross,
      `BrownianGeometry.Jordan.face_decompositions,
      `BrownianGeometry.PlanarMotion.face_balance,
      `BrownianGeometry.PlanarMotion.loop_balance,
      `BrownianGeometry.PlanarMotion.walk_independent,
      `BrownianGeometry.PlanarMotion.height_derivative,
      `BrownianGeometry.height_fderiv,
      `BrownianGeometry.PlanarMotion.crossing_map,
      `BrownianGeometry.Jordan.crossing_map,
      `BrownianGeometry.SourceWalk.circle_moment,
      `BrownianGeometry.PlanarMotion.strip_circle,
      `BrownianGeometry.uniform_of_positive_modes,
      `BrownianGeometry.StripFunction.joint_samples,
      `BrownianGeometry.StripFunction.image_exit_law,
      `BrownianGeometry.PlanarMotion.support_tube,
      `BrownianGeometry.StripFunction.horizontal,
      `BrownianGeometry.StripFunction.up,
      `BrownianGeometry.StripFunction.down,
      `BrownianGeometry.PlanarMotion.jordan_concentrates,
      `BrownianGeometry.Jordan.separates,
      `BrownianGeometry.Jordan.aligned,
      `BrownianGeometry.BandGeometry.both_walls,
      `BrownianGeometry.StripFunction.wall_matches,
      `BrownianGeometry.StripFunction.ranked_data,
      `BrownianGeometry.PlanarMotion.strip_bijective,
      `BrownianGeometry.ExitChart.left,
      `BrownianGeometry.ExitChart.positive,
      `BrownianGeometry.ExitChart.closed_image,
      `BrownianGeometry.ExitChart.BoundaryMatch.limit,
      `BrownianGeometry.ExitChart.similarity_F,
      `BrownianGeometry.Jordan.MarkedMap.holomorphic,
      `BrownianGeometry.Jordan.positive_derivative,
      `BrownianGeometry.Jordan.closed_comparison,
      `BrownianGeometry.Jordan.three_exits,
      `BrownianGeometry.Jordan.disk_positive,
      `BrownianGeometry.Jordan.chance_eq,
      `BrownianGeometry.Angular.radius_deriv,
      `BrownianGeometry.angular_mean,
      `BrownianGeometry.regular_from_real,
      `BrownianGeometry.log_distance_circle,
      `BrownianGeometry.PlanarMotion.strip_horizontal_mean,
      `BrownianGeometry.PlanarMotion.crossing_derivative,
      `BrownianGeometry.PlanarMotion.retained_direction,
      `BrownianGeometry.PlanarMotion.crossing_density,
      `BrownianGeometry.BandGeometry.order_iff,
      `BrownianGeometry.ExitChart.BoundaryMatch.expectation,
      `BrownianGeometry.Jordan.disk_first,
      `BrownianGeometry.Jordan.disk_second,
      `BrownianGeometry.Jordan.disk_cut,
      `BrownianGeometry.Jordan.MarkedMap.homeomorphism]
  for k in required do
    unless trace.visited.contains k do
      throwError "The disk theorem does not depend on {k}"
  for k in [`circleAverage_of_differentiable_on, `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero,
      `Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable,
      `BrownianGeometry.ExitChart.BoundaryMatch.three_exits_of_strip,
      `BrownianGeometry.chord_height] do
    if trace.visited.contains k then throwError "Unexpected dependency {k}"
  logInfo m!"Verified {required.length} dependencies of Jordan.riemann_mapping from the motion through the marked disk."
  logInfo m!"Disk theorem axioms {trace.axioms}"

#check BrownianGeometry.Jordan.signed_count
#check BrownianGeometry.Jordan.riemann_mapping
#check BrownianGeometry.Jordan.unique_disk_match
