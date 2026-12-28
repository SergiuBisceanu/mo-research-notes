import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of BrownianGeometry into a new kernel environment.
Start with precisely the external imports of the proof modules. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `BrownianGeometry}] {}
  let mut deps : Array Import := #[]
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`BrownianGeometry).isPrefixOf mod then
      for dep in md.imports do
        unless (`BrownianGeometry).isPrefixOf dep.module || deps.any (·.module == dep.module) do
          deps := deps.push dep
  let base ← importModules deps {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`BrownianGeometry).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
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
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
