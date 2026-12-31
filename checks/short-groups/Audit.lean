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
#print axioms ShortGroups.finite_of_normal_torsion
#print axioms ShortGroups.Steinberg.Family.finite_on_of_conj
#print axioms ShortGroups.Steinberg.finite_ring
#print axioms ShortGroups.Steinberg.perfect
#print axioms ShortGroups.Steinberg.ShortFamily.extend_x
#print axioms ShortGroups.Paper.circuit_presentation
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
#print axioms ShortGroups.exponential_program_groups
#print axioms ShortGroups.effective_program_groups
#print axioms ShortGroups.states
#print axioms ShortGroups.Beaver.S_mono
#print axioms ShortGroups.linear_comparison
#print axioms ShortGroups.read_order
#print axioms ShortGroups.read_perfect_order
#print axioms ShortGroups.Beaver.read_time
#print axioms ShortGroups.linear_queries
#print axioms ShortGroups.Beaver.upper_degree
#print axioms ShortGroups.beaver_degree
#print axioms ShortGroups.perfect_beaver_degree
#print axioms ShortGroups.bits
#print axioms ShortGroups.degree
#print axioms ShortGroups.perfect_degree
#print axioms ShortGroups.majorant
#print axioms ShortGroups.dominates
#print axioms ShortGroups.one_query
#print axioms ShortGroups.perfect_one_query
#print axioms ShortGroups.two_le_max
#print axioms ShortGroups.two_attained
#print axioms ShortGroups.two_power
#print axioms ShortGroups.Paper.two_raw_bound
#print axioms ShortGroups.Search.Raw.exactOrder_relative
#print axioms ShortGroups.Search.Raw.two_upper_degree
#print axioms ShortGroups.Balls.stable
#print axioms ShortGroups.Balls.ball_large
#print axioms ShortGroups.Balls.size_witness
#print axioms ShortGroups.Balls.wordProblem_partrec
#print axioms ShortGroups.Balls.wordProblem_spec
#print axioms ShortGroups.Balls.ballSize_partrec
#print axioms ShortGroups.Balls.ballSize_spec
#print axioms ShortGroups.Balls.Family.one_query
#print axioms ShortGroups.Balls.Family.no_finiteness_decider
#print axioms ShortGroups.Balls.Family.no_computable_majorant
#print axioms ShortGroups.Balls.Family.degree
#print axioms ShortGroups.Steinberg.Congruence.heisenberg
#print axioms ShortGroups.Steinberg.Congruence.natural
#print axioms ShortGroups.Steinberg.Congruence.kernel_finite_iff
#print axioms ShortGroups.Steinberg.Congruence.kernel_bound
#print axioms ShortGroups.Steinberg.Congruence.matrix_power
#print axioms ShortGroups.Steinberg.Congruence.transfer_two
#print axioms ShortGroups.Steinberg.Congruence.transfer_detect
#print axioms ShortGroups.Steinberg.Congruence.torsion
#print axioms ShortGroups.Steinberg.Congruence.detect
#print axioms ShortGroups.Steinberg.Congruence.residual
#print axioms ShortGroups.Palette.matrix_cancel
#print axioms ShortGroups.PowerWitness.top_term
#print axioms ShortGroups.PowerWitness.no_return
#print axioms ShortGroups.PowerWitness.finite_order_iff
#print axioms ShortGroups.PowerWitness.matrix_finite_order_iff
#print axioms ShortGroups.PowerWitness.packet_ne_zero
#print axioms ShortGroups.PowerWitness.align
#print axioms ShortGroups.PowerWitness.packet_nilpotent
#print axioms ShortGroups.PowerWitness.program_order
#print axioms ShortGroups.PowerWitness.witness_order
#print axioms ShortGroups.PowerWitness.diagonal_ne_zero_iff
#print axioms ShortGroups.PowerWitness.diagonal_order
#print axioms ShortGroups.PowerWitness.named_presentation
#print axioms ShortGroups.PowerWitness.program_generators
#print axioms ShortGroups.PowerWitness.generator_bits
#print axioms ShortGroups.PowerWitness.generator_states
#print axioms ShortGroups.PowerWitness.generator_one_query
#print axioms ShortGroups.PowerWitness.generator_degree
#print axioms ShortGroups.OrderProblem.signs_eq
#print axioms ShortGroups.OrderProblem.word_pr
#print axioms ShortGroups.OrderProblem.order_iff
#print axioms ShortGroups.OrderProblem.matrix_order_iff
#print axioms ShortGroups.OrderProblem.undecidable_steinberg_subgroup
#print axioms ShortGroups.OrderProblem.undecidable_matrix_subgroup
#print axioms ShortGroups.OrderProblem.fixed_presentation
#print axioms ShortGroups.OrderProblem.signed_undecidable
#print axioms ShortGroups.OrderProblem.presented_undecidable
#print axioms ShortGroups.Reader.loop
#print axioms ShortGroups.Reader.stops
#print axioms ShortGroups.Reader.path_laws
#print axioms ShortGroups.Reader.path_ne
#print axioms ShortGroups.FixedVector.packet_projection_iff
#print axioms ShortGroups.FixedVector.witness_projection_iff
#print axioms ShortGroups.FixedVector.witness_representation
#print axioms ShortGroups.Markers.finite
#print axioms ShortGroups.Markers.valid
#print axioms ShortGroups.Markers.nonzero_model
#print axioms ShortGroups.Markers.stops_of_nil
#print axioms ShortGroups.Markers.test
#print axioms ShortGroups.Markers.zero_iff
#print axioms ShortGroups.Markers.marker_iff
#print axioms ShortGroups.Markers.novikov_boone
#print axioms ShortGroups.WordProblem.of_commutator
#print axioms ShortGroups.WordProblem.of_roots
#print axioms ShortGroups.Paper.finite_quotient
#print axioms ShortGroups.Steinberg.Shift.embed_injective
#print axioms ShortGroups.Steinberg.Shift.natural
#print axioms ShortGroups.Steinberg.Collapse.preserve_algebra
#print axioms ShortGroups.Steinberg.Collapse.pairwise_commute
#print axioms ShortGroups.Steinberg.Collapse.square
#print axioms ShortGroups.Steinberg.Collapse.nonidentity
#print axioms ShortGroups.Steinberg.Collapse.collapse_iff
#print axioms ShortGroups.Steinberg.Collapse.survives_subgroup
#print axioms ShortGroups.Steinberg.Collapse.tensor_collapse_iff
#print axioms ShortGroups.Steinberg.Collapse.tensor_survives
#print axioms ShortGroups.OddPhases.token_interval
#print axioms ShortGroups.OddPhases.Layer.read_interval
#print axioms ShortGroups.OddPhases.Literal.different_offsets
#print axioms ShortGroups.OddPhases.Hierarchy.arbitrarily_large
#print axioms ShortGroups.OddPhases.decode_survives
#print axioms ShortGroups.OddPhases.table_invariant
#print axioms ShortGroups.OddPhases.long_words
#print axioms ShortGroups.Truncations.System.finite_iff
#print axioms ShortGroups.Truncations.System.two
#print axioms ShortGroups.Truncations.System.rf
#print axioms ShortGroups.Truncations.System.quotient_power
#print axioms ShortGroups.Truncations.System.rf_two
#print axioms ShortGroups.Truncations.System.size
#print axioms ShortGroups.Truncations.family
#print axioms ShortGroups.Truncations.lower
#print axioms ShortGroups.OneRelation.marker_iff
#print axioms ShortGroups.OneRelation.commute
#print axioms ShortGroups.OneRelation.order_two
#print axioms ShortGroups.OneRelation.collapse_iff
#print axioms ShortGroups.OneRelation.normal_iff
#print axioms ShortGroups.OneRelation.survives
#print axioms ShortGroups.OneRelation.word_pr
#print axioms ShortGroups.OneRelation.read_relation
#print axioms ShortGroups.OneRelation.reduction
#print axioms ShortGroups.OneRelation.undecidable_on_family
#print axioms ShortGroups.OneRelation.words_undecidable
#print axioms ShortGroups.OneRelation.normal_undecidable
#print axioms ShortGroups.Higman.Grid.universal
#print axioms ShortGroups.Higman.Machine.device
#print axioms ShortGroups.Higman.Device.realize
#print axioms ShortGroups.Higman.universal_algebra
#print axioms ShortGroups.Higman.recursive_of_embedding
#print axioms ShortGroups.Higman.higman
#print axioms ShortGroups.OneRelation.fixed_ambient
#print axioms ShortGroups.OneRelation.one_relation
#print axioms ShortGroups.AdianRabin.one_word
#print axioms ShortGroups.adian_rabin_markov
#print axioms ShortGroups.WordGrading.grading
#print axioms ShortGroups.WordGrading.truncates
#print axioms ShortGroups.WordGrading.separated
#print axioms ShortGroups.WordGrading.finite_iff
#print axioms ShortGroups.WordGrading.prefix_sums
#print axioms ShortGroups.WordGrading.matrix_nil
#print axioms ShortGroups.Steinberg.Congruence.Grading.transfers
#print axioms ShortGroups.Steinberg.Congruence.Grading.torsion
#print axioms ShortGroups.Steinberg.Congruence.Offsets.odd_of_relocation
#print axioms ShortGroups.Steinberg.Congruence.Offsets.long_representative
#print axioms ShortGroups.Schreier.run_pr
#print axioms ShortGroups.Schreier.run_spec
#print axioms ShortGroups.Schreier.compile
#print axioms ShortGroups.Truncations.kernel_family
#print axioms ShortGroups.WordGrading.system
#print axioms ShortGroups.WordGrading.kazhdan
#print axioms ShortGroups.Colored.matrixNil
#print axioms ShortGroups.Stability.pad_injective
#print axioms ShortGroups.Colored.Hierarchy.bits
#print axioms ShortGroups.Colored.Hierarchy.property_T
#print axioms ShortGroups.Colored.Hierarchy.one_query
#print axioms ShortGroups.Colored.Hierarchy.degree
#print axioms ShortGroups.Colored.Hierarchy.undecidable
#print axioms ShortGroups.Colored.Hierarchy.dominates
#print axioms ShortGroups.Parameter.Compiled.tableau_selfpoint
#print axioms ShortGroups.Parameter.compiled
#print axioms ShortGroups.Parameter.Compiled.exists_hierarchy
#print axioms ShortGroups.theorem_B
#print axioms ShortGroups.two_degree
#print axioms ShortGroups.two_one_query
#print axioms ShortGroups.two_bits
#print axioms ShortGroups.two_dominates
#print axioms ShortGroups.Colored.Hierarchy.amenability_undecidable
#print axioms ShortGroups.WordGrading.nil_of_exponent
#print axioms ShortGroups.ProTwo.universal
#print axioms ShortGroups.ProTwo.quotient
#print axioms ShortGroups.ProTwo.presentation
#print axioms ShortGroups.ProTwo.finite_iff
#print axioms ShortGroups.WordGrading.long_powers
#print axioms ShortGroups.Colored.Hierarchy.exponent_iff
#print axioms ShortGroups.three_properties
#print axioms ShortGroups.pro_two_undecidable
#print axioms ShortGroups.OneRelation.Short.one_relation_short
#print axioms ShortGroups.OneRelation.Short.bound
#print axioms ShortGroups.Dictionary.signed
#print axioms ShortGroups.Kazhdan.all_ranks
#print axioms ShortGroups.Kazhdan.congruence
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
      `ShortGroups.finite_of_normal_torsion,
      `ShortGroups.Steinberg.Family.finite_on_of_conj,
      `ShortGroups.Steinberg.finite_ring,
      `ShortGroups.Steinberg.perfect,
      `ShortGroups.Steinberg.ShortFamily.extend_x,
      `ShortGroups.Paper.circuit_presentation,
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
      `ShortGroups.exponential_program_groups,
      `ShortGroups.effective_program_groups,
      `ShortGroups.states,
      `ShortGroups.Beaver.S_mono,
      `ShortGroups.linear_comparison,
      `ShortGroups.read_order,
      `ShortGroups.read_perfect_order,
      `ShortGroups.Beaver.read_time,
      `ShortGroups.linear_queries,
      `ShortGroups.Beaver.upper_degree,
      `ShortGroups.beaver_degree,
      `ShortGroups.perfect_beaver_degree,
      `ShortGroups.bits,
      `ShortGroups.degree,
      `ShortGroups.perfect_degree,
      `ShortGroups.majorant,
      `ShortGroups.dominates,
      `ShortGroups.one_query,
      `ShortGroups.perfect_one_query,
      `ShortGroups.two_le_max,
      `ShortGroups.two_attained,
      `ShortGroups.two_power,
      `ShortGroups.Paper.two_raw_bound,
      `ShortGroups.Search.Raw.exactOrder_relative,
      `ShortGroups.Search.Raw.two_upper_degree,
      `ShortGroups.Balls.stable,
      `ShortGroups.Balls.ball_large,
      `ShortGroups.Balls.size_witness,
      `ShortGroups.Balls.wordProblem_partrec,
      `ShortGroups.Balls.wordProblem_spec,
      `ShortGroups.Balls.ballSize_partrec,
      `ShortGroups.Balls.ballSize_spec,
      `ShortGroups.Balls.Family.one_query,
      `ShortGroups.Balls.Family.no_finiteness_decider,
      `ShortGroups.Balls.Family.no_computable_majorant,
      `ShortGroups.Balls.Family.degree,
      `ShortGroups.Steinberg.Congruence.heisenberg,
      `ShortGroups.Steinberg.Congruence.natural,
      `ShortGroups.Steinberg.Congruence.kernel_finite_iff,
      `ShortGroups.Steinberg.Congruence.kernel_bound,
      `ShortGroups.Steinberg.Congruence.matrix_power,
      `ShortGroups.Steinberg.Congruence.transfer_two,
      `ShortGroups.Steinberg.Congruence.transfer_detect,
      `ShortGroups.Steinberg.Congruence.torsion,
      `ShortGroups.Steinberg.Congruence.detect,
      `ShortGroups.Steinberg.Congruence.residual,
      `ShortGroups.Palette.matrix_cancel,
      `ShortGroups.PowerWitness.top_term,
      `ShortGroups.PowerWitness.no_return,
      `ShortGroups.PowerWitness.finite_order_iff,
      `ShortGroups.PowerWitness.matrix_finite_order_iff,
      `ShortGroups.PowerWitness.packet_ne_zero,
      `ShortGroups.PowerWitness.align,
      `ShortGroups.PowerWitness.packet_nilpotent,
      `ShortGroups.PowerWitness.program_order,
      `ShortGroups.PowerWitness.witness_order,
      `ShortGroups.PowerWitness.diagonal_ne_zero_iff,
      `ShortGroups.PowerWitness.diagonal_order,
      `ShortGroups.PowerWitness.named_presentation,
      `ShortGroups.PowerWitness.program_generators,
      `ShortGroups.PowerWitness.generator_bits,
      `ShortGroups.PowerWitness.generator_states,
      `ShortGroups.PowerWitness.generator_one_query,
      `ShortGroups.PowerWitness.generator_degree,
      `ShortGroups.OrderProblem.signs_eq,
      `ShortGroups.OrderProblem.word_pr,
      `ShortGroups.OrderProblem.order_iff,
      `ShortGroups.OrderProblem.matrix_order_iff,
      `ShortGroups.OrderProblem.undecidable_steinberg_subgroup,
      `ShortGroups.OrderProblem.undecidable_matrix_subgroup,
      `ShortGroups.OrderProblem.fixed_presentation,
      `ShortGroups.OrderProblem.signed_undecidable,
      `ShortGroups.OrderProblem.presented_undecidable,
      `ShortGroups.Reader.loop,
      `ShortGroups.Reader.stops,
      `ShortGroups.Reader.path_laws,
      `ShortGroups.Reader.path_ne,
      `ShortGroups.FixedVector.packet_projection_iff,
      `ShortGroups.FixedVector.witness_projection_iff,
      `ShortGroups.FixedVector.witness_representation,
      `ShortGroups.Markers.finite,
      `ShortGroups.Markers.valid,
      `ShortGroups.Markers.nonzero_model,
      `ShortGroups.Markers.stops_of_nil,
      `ShortGroups.Markers.test,
      `ShortGroups.Markers.zero_iff,
      `ShortGroups.Markers.marker_iff,
      `ShortGroups.Markers.novikov_boone,
      `ShortGroups.WordProblem.of_commutator,
      `ShortGroups.WordProblem.of_roots,
      `ShortGroups.Paper.finite_quotient,
      `ShortGroups.Steinberg.Shift.embed_injective,
      `ShortGroups.Steinberg.Shift.natural,
      `ShortGroups.Steinberg.Collapse.preserve_algebra,
      `ShortGroups.Steinberg.Collapse.pairwise_commute,
      `ShortGroups.Steinberg.Collapse.square,
      `ShortGroups.Steinberg.Collapse.nonidentity,
      `ShortGroups.Steinberg.Collapse.collapse_iff,
      `ShortGroups.Steinberg.Collapse.survives_subgroup,
      `ShortGroups.Steinberg.Collapse.tensor_collapse_iff,
      `ShortGroups.Steinberg.Collapse.tensor_survives,
      `ShortGroups.OddPhases.token_interval,
      `ShortGroups.OddPhases.Layer.read_interval,
      `ShortGroups.OddPhases.Literal.different_offsets,
      `ShortGroups.OddPhases.Hierarchy.arbitrarily_large,
      `ShortGroups.OddPhases.decode_survives,
      `ShortGroups.OddPhases.table_invariant,
      `ShortGroups.OddPhases.long_words,
      `ShortGroups.Truncations.System.finite_iff,
      `ShortGroups.Truncations.System.two,
      `ShortGroups.Truncations.System.rf,
      `ShortGroups.Truncations.System.quotient_power,
      `ShortGroups.Truncations.System.rf_two,
      `ShortGroups.Truncations.System.size,
      `ShortGroups.Truncations.family,
      `ShortGroups.Truncations.lower,
      `ShortGroups.OneRelation.marker_iff,
      `ShortGroups.OneRelation.commute,
      `ShortGroups.OneRelation.order_two,
      `ShortGroups.OneRelation.collapse_iff,
      `ShortGroups.OneRelation.normal_iff,
      `ShortGroups.OneRelation.survives,
      `ShortGroups.OneRelation.word_pr,
      `ShortGroups.OneRelation.read_relation,
      `ShortGroups.OneRelation.reduction,
      `ShortGroups.OneRelation.undecidable_on_family,
      `ShortGroups.OneRelation.words_undecidable,
      `ShortGroups.OneRelation.normal_undecidable,
      `ShortGroups.Higman.Grid.universal,
      `ShortGroups.Higman.Machine.device,
      `ShortGroups.Higman.Device.realize,
      `ShortGroups.Higman.universal_algebra,
      `ShortGroups.Higman.recursive_of_embedding,
      `ShortGroups.Higman.higman,
      `ShortGroups.OneRelation.fixed_ambient,
      `ShortGroups.OneRelation.one_relation,
      `ShortGroups.AdianRabin.one_word,
      `ShortGroups.adian_rabin_markov,
      `ShortGroups.WordGrading.grading,
      `ShortGroups.WordGrading.truncates,
      `ShortGroups.WordGrading.separated,
      `ShortGroups.WordGrading.finite_iff,
      `ShortGroups.WordGrading.prefix_sums,
      `ShortGroups.WordGrading.matrix_nil,
      `ShortGroups.Steinberg.Congruence.Grading.transfers,
      `ShortGroups.Steinberg.Congruence.Grading.torsion,
      `ShortGroups.Steinberg.Congruence.Offsets.odd_of_relocation,
      `ShortGroups.Steinberg.Congruence.Offsets.long_representative,
      `ShortGroups.Schreier.run_pr,
      `ShortGroups.Schreier.run_spec,
      `ShortGroups.Schreier.compile,
      `ShortGroups.Truncations.kernel_family,
      `ShortGroups.WordGrading.system,
      `ShortGroups.WordGrading.kazhdan,
      `ShortGroups.Colored.matrixNil,
      `ShortGroups.Stability.pad_injective,
      `ShortGroups.Colored.Hierarchy.bits,
      `ShortGroups.Colored.Hierarchy.property_T,
      `ShortGroups.Colored.Hierarchy.one_query,
      `ShortGroups.Colored.Hierarchy.degree,
      `ShortGroups.Colored.Hierarchy.undecidable,
      `ShortGroups.Colored.Hierarchy.dominates,
      `ShortGroups.Parameter.Compiled.tableau_selfpoint,
      `ShortGroups.Parameter.compiled,
      `ShortGroups.Parameter.Compiled.exists_hierarchy,
      `ShortGroups.theorem_B,
      `ShortGroups.two_degree,
      `ShortGroups.two_one_query,
      `ShortGroups.two_bits,
      `ShortGroups.two_dominates,
      `ShortGroups.Colored.Hierarchy.amenability_undecidable,
      `ShortGroups.WordGrading.nil_of_exponent,
      `ShortGroups.ProTwo.universal,
      `ShortGroups.ProTwo.quotient,
      `ShortGroups.ProTwo.presentation,
      `ShortGroups.ProTwo.finite_iff,
      `ShortGroups.WordGrading.long_powers,
      `ShortGroups.Colored.Hierarchy.exponent_iff,
      `ShortGroups.three_properties,
      `ShortGroups.pro_two_undecidable,
      `ShortGroups.OneRelation.Short.one_relation_short,
      `ShortGroups.OneRelation.Short.bound,
      `ShortGroups.Dictionary.signed,
      `ShortGroups.Kazhdan.all_ranks,
      `ShortGroups.Kazhdan.congruence,
      `ShortGroups.not_computable] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
