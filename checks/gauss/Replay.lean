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
