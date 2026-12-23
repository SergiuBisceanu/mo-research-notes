import ShortGroups
import Lean.Util.CollectAxioms

#print axioms ShortGroups.Sampling.stride_formula
#print axioms ShortGroups.Sampling.encode_formula
#print axioms ShortGroups.Sampling.stride_stable
#print axioms ShortGroups.Sampling.decode
#print axioms ShortGroups.Sampling.trigger_sound
#print axioms ShortGroups.Sampling.trigger_iff
#print axioms ShortGroups.Verifier.success_iff
#print axioms ShortGroups.Verifier.rollback
#print axioms ShortGroups.Verifier.reachable_iff
#print axioms ShortGroups.Verifier.reaches_zero_iff
#print axioms ShortGroups.Tower.bounded_iff
#print axioms ShortGroups.Tower.long_word
#print axioms ShortGroups.fromTests
#print axioms ShortGroups.Selector.build_lookup
#print axioms ShortGroups.Selector.budget_bound
#print axioms ShortGroups.Selector.expand_lookup
#print axioms ShortGroups.Phases.orthogonal
#print axioms ShortGroups.Phases.shift
#print axioms ShortGroups.Paths.path_entry
#print axioms ShortGroups.Paths.edge_bit
#print axioms ShortGroups.Paths.phase_of_bits
#print axioms ShortGroups.Paths.counted_replacement
#print axioms ShortGroups.Paths.size_bound
#print axioms ShortGroups.Steinberg.quotientEquiv
#print axioms ShortGroups.Steinberg.root_injective
#print axioms ShortGroups.Steinberg.order_bound
#print axioms ShortGroups.Steinberg.Family.name_circuit
#print axioms ShortGroups.Steinberg.Family.name_selector
#print axioms ShortGroups.finite_span
#print axioms ShortGroups.prefixes
#print axioms ShortGroups.realize
#print axioms ShortGroups.Realization.finite_iff
#print axioms ShortGroups.Realization.time_le_max
#print axioms ShortGroups.lower
#print axioms ShortGroups.upper
#print axioms ShortGroups.cutoff
#print axioms ShortGroups.no_computable_majorant
#print axioms ShortGroups.Order.two_certificates
#print axioms ShortGroups.Paper.arbitrary_presentation
#print axioms ShortGroups.Paper.attained
#print axioms ShortGroups.Paper.present
#print axioms ShortGroups.Paper.word_group
#print axioms ShortGroups.Steinberg.finite_ring
#print axioms ShortGroups.Steinberg.perfect
#print axioms ShortGroups.Steinberg.ShortFamily.extend_x
#print axioms ShortGroups.Span.Presentation.compile
#print axioms ShortGroups.Span.Presentation.linear_charge
#print axioms ShortGroups.Search.upper
#print axioms ShortGroups.Search.finite_iff
#print axioms ShortGroups.Search.run_partrec
#print axioms ShortGroups.Search.upper_degree
#print axioms ShortGroups.Search.perfect_upper_degree
#print axioms ShortGroups.Rules.realize_program
#print axioms ShortGroups.Interpreter.bounded_iff
#print axioms ShortGroups.Interpreter.universal
#print axioms ShortGroups.Interpreter.comparison
#print axioms ShortGroups.Block.comparison
#print axioms ShortGroups.Block.degree
#print axioms ShortGroups.Block.perfect_degree
#print axioms ShortGroups.Block.no_bound
#print axioms ShortGroups.Block.dominates
#print axioms ShortGroups.StateCode.print_long
#print axioms ShortGroups.StateCode.length_bound
#print axioms ShortGroups.Printer.literal
#print axioms ShortGroups.Label.decode_encode
#print axioms ShortGroups.Room.diagonal
#print axioms ShortGroups.Transfer.Bridge.readWord
#print axioms ShortGroups.Transfer.tower
#print axioms ShortGroups.Transfer.propagate
#print axioms ShortGroups.Ownership.Grammar.between
#print axioms ShortGroups.Locality.Reading.projection
#print axioms ShortGroups.Acquire.simulation
#print axioms ShortGroups.Readout.Setup.update
#print axioms ShortGroups.Cursor.isolated
#print axioms ShortGroups.Cursor.guard
#print axioms ShortGroups.Cursor.update
#print axioms ShortGroups.Line.Machine.self_check
#print axioms ShortGroups.Line.Machine.at_widths
#print axioms ShortGroups.Tableau.Circuit.packed_iff
#print axioms ShortGroups.Control.Plan.Region.acceptance_iff
#print axioms ShortGroups.Control.Plan.Region.rollback_all
#print axioms ShortGroups.Rules.assemble
#print axioms ShortGroups.Rules.visible
#print axioms ShortGroups.Rules.Plain.projection
#print axioms ShortGroups.Invariance.clock_independence
#print axioms ShortGroups.Invariance.comparison
#print axioms ShortGroups.Invariance.upper
#print axioms ShortGroups.Crossing.Format.reading
#print axioms ShortGroups.Crossing.Format.update
#print axioms ShortGroups.Crossing.Format.guard
#print axioms ShortGroups.Diagonal.uniform
#print axioms ShortGroups.Diagonal.curry_at
#print axioms ShortGroups.Diagonal.fixed
#print axioms ShortGroups.Diagonal.literal
#print axioms ShortGroups.Line.Diagonal.checked
#print axioms ShortGroups.Line.Diagonal.template
#print axioms ShortGroups.Line.Diagonal.self
#print axioms ShortGroups.Beaver.time_iff
#print axioms ShortGroups.Beaver.decode_bits
#print axioms ShortGroups.Beaver.literal_bits
#print axioms ShortGroups.Beaver.literal_effective
#print axioms ShortGroups.Beaver.state_to_U
#print axioms ShortGroups.Beaver.upper
#print axioms ShortGroups.Beaver.lower
#print axioms ShortGroups.Beaver.comparison
#print axioms ShortGroups.Block.idle_cut
#print axioms ShortGroups.Block.idle_interval
#print axioms ShortGroups.Block.Parse.includes
#print axioms ShortGroups.Block.Parse.Rules.parse
#print axioms ShortGroups.Block.Parse.Rules.head
#print axioms ShortGroups.Modes.Geometry.survival_iff
#print axioms ShortGroups.Modes.Geometry.read_overlay
#print axioms ShortGroups.Modes.Geometry.simulate_overlay
#print axioms ShortGroups.Modes.witness_kill
#print axioms ShortGroups.Modes.witness_move
#print axioms ShortGroups.Raw.geometry
#print axioms ShortGroups.Raw.put_injective
#print axioms ShortGroups.Raw.blocks_switch
#print axioms ShortGroups.Raw.Slots.semantics
#print axioms ShortGroups.Relabel.Forward.witness
#print axioms ShortGroups.Relabel.Forward.spelling
#print axioms ShortGroups.Relabel.Reflect.reading
#print axioms ShortGroups.Raw.emit
#print axioms ShortGroups.Raw.emit_zero
#print axioms ShortGroups.Raw.read_back
#print axioms ShortGroups.Raw.back_zero
#print axioms ShortGroups.Raw.reading
#print axioms ShortGroups.Raw.change
#print axioms ShortGroups.Raw.detect
#print axioms ShortGroups.Raw.parse_rules
#print axioms ShortGroups.Raw.Compiler.certificate
#print axioms ShortGroups.Raw.Compiler.degree
#print axioms ShortGroups.Raw.Compiler.perfect_degree
#print axioms ShortGroups.Raw.Compiler.majorant
#print axioms ShortGroups.Raw.Compiler.bits
#print axioms ShortGroups.Raw.Compiler.states

#print axioms ShortGroups.Beaver.driver_U
#print axioms ShortGroups.Clock.runner
#print axioms ShortGroups.Clock.Finite.watch_iff
#print axioms ShortGroups.Clock.Finite.watch_test
#print axioms ShortGroups.Raw.Standard.Recognizes.sound
#print axioms ShortGroups.Raw.Standard.Recognizes.complete
#print axioms ShortGroups.Raw.Standard.Fields.decoded
#print axioms ShortGroups.Raw.Standard.Fields.accepts
#print axioms ShortGroups.Raw.Standard.Wiring.Simple.run
#print axioms ShortGroups.Raw.Standard.Wiring.trial_iff
#print axioms ShortGroups.Raw.Standard.Wiring.trial_test
#print axioms ShortGroups.Raw.Standard.Wiring.decode
#print axioms ShortGroups.Raw.Standard.Wiring.pass_iff
#print axioms OAI.SourceBurnside.SourceMachine.tableau_selfpoint
#print axioms ShortGroups.Raw.Standard.Wiring.Physical.simple
#print axioms ShortGroups.Raw.Standard.Wiring.Physical.launch
#print axioms ShortGroups.Raw.Standard.Wiring.uniform
#print axioms ShortGroups.Raw.Standard.Wiring.fixed
#print axioms ShortGroups.Raw.Standard.Wiring.exists_rules
#print axioms ShortGroups.program_groups
#print axioms ShortGroups.effective_program_groups
#print axioms ShortGroups.states
#print axioms ShortGroups.bits
#print axioms ShortGroups.degree
#print axioms ShortGroups.perfect_degree
#print axioms ShortGroups.majorant
#print axioms ShortGroups.dominates
#print axioms ShortGroups.one_query
#print axioms ShortGroups.perfect_one_query
#print axioms ShortGroups.not_computable

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`ShortGroups).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`ShortGroups.Sampling.stride_formula,
      `ShortGroups.Sampling.encode_formula,
      `ShortGroups.Sampling.stride_stable,
      `ShortGroups.Sampling.decode,
      `ShortGroups.Sampling.trigger_sound,
      `ShortGroups.Sampling.trigger_iff,
      `ShortGroups.Verifier.success_iff,
      `ShortGroups.Verifier.rollback,
      `ShortGroups.Verifier.reachable_iff,
      `ShortGroups.Verifier.reaches_zero_iff,
      `ShortGroups.Tower.bounded_iff,
      `ShortGroups.Tower.long_word,
      `ShortGroups.fromTests,
      `ShortGroups.Selector.build_lookup,
      `ShortGroups.Selector.budget_bound,
      `ShortGroups.Selector.expand_lookup,
      `ShortGroups.Phases.orthogonal,
      `ShortGroups.Phases.shift,
      `ShortGroups.Paths.path_entry,
      `ShortGroups.Paths.edge_bit,
      `ShortGroups.Paths.phase_of_bits,
      `ShortGroups.Paths.counted_replacement,
      `ShortGroups.Paths.size_bound,
      `ShortGroups.Steinberg.quotientEquiv,
      `ShortGroups.Steinberg.root_injective,
      `ShortGroups.Steinberg.order_bound,
      `ShortGroups.Steinberg.Family.name_circuit,
      `ShortGroups.Steinberg.Family.name_selector,
      `ShortGroups.finite_span,
      `ShortGroups.prefixes,
      `ShortGroups.realize,
      `ShortGroups.Realization.finite_iff,
      `ShortGroups.Realization.time_le_max,
      `ShortGroups.lower,
      `ShortGroups.upper,
      `ShortGroups.cutoff,
      `ShortGroups.no_computable_majorant,
      `ShortGroups.Order.two_certificates,
      `ShortGroups.Paper.arbitrary_presentation,
      `ShortGroups.Paper.attained,
      `ShortGroups.Paper.present,
      `ShortGroups.Paper.word_group,
      `ShortGroups.Steinberg.finite_ring,
      `ShortGroups.Steinberg.perfect,
      `ShortGroups.Steinberg.ShortFamily.extend_x,
      `ShortGroups.Span.Presentation.compile,
      `ShortGroups.Span.Presentation.linear_charge,
      `ShortGroups.Search.upper,
      `ShortGroups.Search.finite_iff,
      `ShortGroups.Search.run_partrec,
      `ShortGroups.Search.upper_degree,
      `ShortGroups.Search.perfect_upper_degree,
      `ShortGroups.Rules.realize_program,
      `ShortGroups.Interpreter.bounded_iff,
      `ShortGroups.Interpreter.universal,
      `ShortGroups.Interpreter.comparison,
      `ShortGroups.Block.comparison,
      `ShortGroups.Block.degree,
      `ShortGroups.Block.perfect_degree,
      `ShortGroups.Block.no_bound,
      `ShortGroups.Block.dominates,
      `ShortGroups.StateCode.print_long,
      `ShortGroups.StateCode.length_bound,
      `ShortGroups.Printer.literal,
      `ShortGroups.Label.decode_encode,
      `ShortGroups.Room.diagonal,
      `ShortGroups.Transfer.Bridge.readWord,
      `ShortGroups.Transfer.tower,
      `ShortGroups.Transfer.propagate,
      `ShortGroups.Ownership.Grammar.between,
      `ShortGroups.Locality.Reading.projection,
      `ShortGroups.Acquire.simulation,
      `ShortGroups.Readout.Setup.update,
      `ShortGroups.Cursor.isolated,
      `ShortGroups.Cursor.guard,
      `ShortGroups.Cursor.update,
      `ShortGroups.Line.Machine.self_check,
      `ShortGroups.Line.Machine.at_widths,
      `ShortGroups.Tableau.Circuit.packed_iff,
      `ShortGroups.Control.Plan.Region.acceptance_iff,
      `ShortGroups.Control.Plan.Region.rollback_all,
      `ShortGroups.Rules.assemble,
      `ShortGroups.Rules.visible,
      `ShortGroups.Rules.Plain.projection,
      `ShortGroups.Invariance.clock_independence,
      `ShortGroups.Invariance.comparison,
      `ShortGroups.Invariance.upper,
      `ShortGroups.Crossing.Format.reading,
      `ShortGroups.Crossing.Format.update,
      `ShortGroups.Crossing.Format.guard,
      `ShortGroups.Diagonal.uniform,
      `ShortGroups.Diagonal.curry_at,
      `ShortGroups.Diagonal.fixed,
      `ShortGroups.Diagonal.literal,
      `ShortGroups.Line.Diagonal.checked,
      `ShortGroups.Line.Diagonal.template,
      `ShortGroups.Line.Diagonal.self,
      `ShortGroups.Beaver.time_iff,
      `ShortGroups.Beaver.decode_bits,
      `ShortGroups.Beaver.literal_bits,
      `ShortGroups.Beaver.literal_effective,
      `ShortGroups.Beaver.state_to_U,
      `ShortGroups.Beaver.upper,
      `ShortGroups.Beaver.lower,
      `ShortGroups.Beaver.comparison,
      `ShortGroups.Block.idle_cut,
      `ShortGroups.Block.idle_interval,
      `ShortGroups.Block.Parse.includes,
      `ShortGroups.Block.Parse.Rules.parse,
      `ShortGroups.Block.Parse.Rules.head,
      `ShortGroups.Modes.Geometry.survival_iff,
      `ShortGroups.Modes.Geometry.read_overlay,
      `ShortGroups.Modes.Geometry.simulate_overlay,
      `ShortGroups.Modes.witness_kill,
      `ShortGroups.Modes.witness_move,
      `ShortGroups.Raw.geometry,
      `ShortGroups.Raw.put_injective,
      `ShortGroups.Raw.blocks_switch,
      `ShortGroups.Raw.Slots.semantics,
      `ShortGroups.Relabel.Forward.witness,
      `ShortGroups.Relabel.Forward.spelling,
      `ShortGroups.Relabel.Reflect.reading,
      `ShortGroups.Raw.emit,
      `ShortGroups.Raw.emit_zero,
      `ShortGroups.Raw.read_back,
      `ShortGroups.Raw.back_zero,
      `ShortGroups.Raw.reading,
      `ShortGroups.Raw.change,
      `ShortGroups.Raw.detect,
      `ShortGroups.Raw.parse_rules,
      `ShortGroups.Raw.Compiler.certificate,
      `ShortGroups.Raw.Compiler.degree,
      `ShortGroups.Raw.Compiler.perfect_degree,
      `ShortGroups.Raw.Compiler.majorant,
      `ShortGroups.Raw.Compiler.bits,
      `ShortGroups.Raw.Compiler.states,
      `ShortGroups.Beaver.driver_U,
      `ShortGroups.Clock.runner,
      `ShortGroups.Clock.Finite.watch_iff,
      `ShortGroups.Clock.Finite.watch_test,
      `ShortGroups.Raw.Standard.Recognizes.sound,
      `ShortGroups.Raw.Standard.Recognizes.complete,
      `ShortGroups.Raw.Standard.Fields.decoded,
      `ShortGroups.Raw.Standard.Fields.accepts,
      `ShortGroups.Raw.Standard.Wiring.Simple.run,
      `ShortGroups.Raw.Standard.Wiring.trial_iff,
      `ShortGroups.Raw.Standard.Wiring.trial_test,
      `ShortGroups.Raw.Standard.Wiring.decode,
      `ShortGroups.Raw.Standard.Wiring.pass_iff,
      `OAI.SourceBurnside.SourceMachine.tableau_selfpoint,
      `ShortGroups.Raw.Standard.Wiring.Physical.simple,
      `ShortGroups.Raw.Standard.Wiring.Physical.launch,
      `ShortGroups.Raw.Standard.Wiring.uniform,
      `ShortGroups.Raw.Standard.Wiring.fixed,
      `ShortGroups.Raw.Standard.Wiring.exists_rules,
      `ShortGroups.program_groups,
      `ShortGroups.effective_program_groups,
      `ShortGroups.states,
      `ShortGroups.bits,
      `ShortGroups.degree,
      `ShortGroups.perfect_degree,
      `ShortGroups.majorant,
      `ShortGroups.dominates,
      `ShortGroups.one_query,
      `ShortGroups.perfect_one_query,
      `ShortGroups.not_computable] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
