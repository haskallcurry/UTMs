import UTMs

/-!
Run `lake env lean tools/Check.lean` after building the project.
Inspect the transition table, public theorems and their logical dependencies.
-/

open UTMs

#print Binary14.table
#print Binary14.Result.compute
#print Binary14.Result.gap
#check Binary14.dimensions
#check Binary14.halting_instruction
#check Binary14.Example.visits
#check Binary14.Example.full_steps
#check Binary14.universal_input
#check Binary14.repetition_complete
#check Binary14.Variant.same_tape
#check Binary14.Route.count
#check Binary14.Route.distinct
#check Binary14.Route.halt
#check Binary14.Route.Search.space
#check Binary14.Route.Search.classification
#check Binary14.Route.same_result
#check Binary14.Route.same_tally
#check Binary14.Route.adjacent_output
#check Binary14.Route.fixed_complete
#check Binary14.Route.file_universal
#check Binary14.Route.interpreter
#check Binary14.Route.halt_times
#check Binary14.Route.Example.output
#check Binary14.Route.Example.visits
#check Binary14.Route.Example.exact_time
#check Binary14.Compact.simulates
#check Binary14.Compact.universal
#check Binary14.Compact.variants
#check Binary14.Compact.interpreter
#check Binary14.Compact.one_state_program_cells
#check Binary14.Compact.input_length
#check Binary14.Compact.exported
#check Binary14.Compact.exported_size
#check Binary14.Compact.file_universal
#check Binary14.Compact.file_measures
#check Binary14.Compact.run_correct
#check Binary14.Motion.exact_steps
#check Binary14.Motion.run_correct
#check Binary14.Motion.Example.steps
#check Binary14.Compact.Example.sizes
#check Binary14.Compact.Example.two
#check Binary14.Poly.simulates
#check Binary14.Poly.halts
#check Binary14.Poly.universal
#check Binary14.Poly.linear_input
#check Binary14.Poly.polynomial
#check Binary14.Poly.time
#check Binary14.Poly.input_primrec
#check Binary14.Poly.read_primrec
#check Binary14.Poly.readD_primrec
#check Binary14.Poly.label_count
#check Binary14.Poly.length_eq
#check Binary14.Poly.run_correct
#check Binary14.Poly.packets_correct
#check Binary14.Route.same_monitor
#check Binary14.Route.monitor_time
#check Binary14.Compact.Rules.trace
#check Binary14.Poly.full_trace
#check Binary14.Poly.with_reader
#check Binary14.Poly.reader_primrec
#check Binary14.Poly.checkpoint_next
#check Binary14.Poly.timed_reader
#check Binary14.Poly.predict_correct
#check Binary14.Poly.inspect_correct
#check Binary14.Watch.Recorder.follows
#check Binary14.Watch.Recorder.projects
#check Binary14.Poly.recorded_output
#check Binary14.Poly.recorded_answer
#check Binary14.Poly.record_correct
#check Binary14.Poly.record_eq
#check Binary14.Poly.Example.sweep_forever
#check Binary14.Poly.Example.sweep_trace
#check Binary14.Poly.Example.one_record
#check Binary14.Poly.Example.thirteen
#check Binary14.Poly.Example.by_source
#check Binary14.Poly.Example.by_packets
#check Binary14.Poly.Example.self_correct
#check Binary14.Reduce.Plan.checked
#check Binary14.Reduce.Plan.Valid.simulates
#check Binary14.Reduce.Plan.Valid.run
#check Binary14.Reduce.Plan.Valid.lift
#check Binary14.Reduce.Plan.Valid.measures
#check Binary14.Reduce.Plan.Valid.packets_correct
#check Binary14.Reduce.valid
#check Binary14.Reduce.depth_le
#check Binary14.Reduce.Numeric.program_le
#check Binary14.Reduce.Numeric.exported
#check Binary14.Reduce.Numeric.exported_size
#check Binary14.Reduce.Numeric.file_universal
#check Binary14.Reduce.Numeric.file_primrec
#check Binary14.Reduce.Numeric.interpreter
#check Binary14.Reduce.Numeric.run_correct
#check Binary14.Reduce.Numeric.packets_correct
#check Binary14.Reduce.Numeric.output
#check Binary14.Reduce.Decision.word_le
#check Binary14.Reduce.Decision.file_linear
#check Binary14.Reduce.Decision.bound_le
#check Binary14.Reduce.Decision.polynomial
#check Binary14.Reduce.Decision.file_time
#check Binary14.Reduce.Decision.exported
#check Binary14.Reduce.Decision.exported_size
#check Binary14.Reduce.Decision.file_universal
#check Binary14.Reduce.Decision.file_primrec
#check Binary14.Reduce.Decision.run_correct
#check Binary14.Reduce.Decision.packets_correct
#check Binary14.Reduce.Decision.output
#check Binary14.Reduce.Example.two
#check Binary14.Reduce.Example.bit
#check Binary14.Reduce.Example.self
#check Binary14.Solo.Controller.one
#check Binary14.Solo.Controller.halt
#check Binary14.Solo.packet_simulation
#check Binary14.Solo.complete
#check Binary14.Solo.file_universal
#check Binary14.Solo.file_primrec
#check Binary14.Solo.file_time
#check Binary14.Solo.file_linear
#check Binary14.Solo.polynomial
#check Binary14.Solo.exported_size
#check Binary14.Solo.clock_correct
#check Binary14.Solo.run_correct
#check Binary14.Solo.packets_correct
#check Binary14.Solo.output
#check Binary14.Solo.Example.bit
#check Binary14.Solo.Example.self
#check Binary14.Dense.ask_eq
#check Binary14.Dense.expose
#check Binary14.Dense.area_bound
#check Binary14.Dense.ink_bound
#check Binary14.Dense.scale_bound
#check Binary14.Dense.period_bound
#check Binary14.Dense.program_bound
#check Binary14.Dense.data_bound
#check Binary14.Dense.Numeric.exported
#check Binary14.Dense.Numeric.exported_size
#check Binary14.Dense.Numeric.file_universal
#check Binary14.Dense.Numeric.file_primrec
#check Binary14.Dense.Numeric.interpreter
#check Binary14.Dense.Numeric.run_correct
#check Binary14.Dense.Numeric.packets_correct
#check Binary14.Dense.Numeric.output
#check Binary14.Dense.Decision.exported
#check Binary14.Dense.Decision.exported_size
#check Binary14.Dense.Decision.file_universal
#check Binary14.Dense.Decision.linear
#check Binary14.Dense.Decision.file_time
#check Binary14.Dense.Decision.packets_correct
#check Binary14.Dense.Decision.output
#check Binary14.Dense.solo_polynomial
#check Binary14.Dense.poly_polynomial
#check Binary14.Dense.solo_correct
#check Binary14.Dense.poly_correct
#check Binary14.Dense.solo_primrec
#check Binary14.Dense.poly_primrec
#check Binary14.Dense.Example.two
#check Binary14.Dense.Example.bit
#check Binary14.Dense.Example.one
#check Binary14.Dense.Example.self
#check Binary14.Dense.Example.measured
#check Binary14.Result.universal
#check Binary14.Result.functional_universality
#check Binary14.Result.shared_interpreter
#check Binary14.Result.Repeat.universal
#check Binary14.Result.one_block_interpreter
#check Binary14.Observe.full_trace
#check Binary14.Observe.read_independent
#check Binary14.Observe.read_primrec
#check Binary14.Observe.repeated_trace
#check Binary14.Observe.counted_trace
#check Binary14.Observe.events_primrec
#check Binary14.Observe.sample_primrec
#check Binary14.Observe.counted_repeated
#check Binary14.Access.packed_bit
#check Binary14.Access.program_read
#check Binary14.Access.first_row
#check Binary14.Access.length
#check Binary14.Access.read
#check Binary14.Fixed.lengths
#check Binary14.Fixed.input_length
#check Binary14.Fixed.self_simulation
#check Binary14.Fixed.complete
#check Binary14.Fixed.interpreter
#check Binary14.Fixed.universal
#check Binary14.Fixed.all_counts
#check Binary14.Fixed.output_length
#check Binary14.Fixed.trace
#check Binary14.Fixed.reader_length
#check Binary14.Fixed.reader_cell
#check Binary14.Fixed.Example.six
#check Binary14.Fixed.Example.least
#check Binary14.Fixed.Example.seven
#check Binary14.Fixed.Example.padded
#check Binary14.Observe.padded
#check Binary14.Observe.unpadded
#check Binary14.Observe.tally_output
#check Binary14.Fixed.tally_output
#check Binary14.Fixed.counter_universal
#check Binary14.Fixed.counter_interpreter
#check Binary14.Fixed.run_correct
#check Binary14.Fixed.wrapped_output
#check Binary14.Fixed.wrapped_diverges
#check Binary14.Result.run_correct
#check Binary14.Result.Example.thirteen
#check Grill13.universal
#check Grill13.fixed_program_complete

#print axioms Binary14.dimensions
#print axioms Binary14.halting_instruction
#print axioms Binary14.Example.visits
#print axioms Binary14.Example.full_steps
#print axioms Binary14.universal_input
#print axioms Binary14.repetition_complete
#print axioms Binary14.Variant.same_tape
#print axioms Binary14.Route.count
#print axioms Binary14.Route.distinct
#print axioms Binary14.Route.halt
#print axioms Binary14.Route.Search.space
#print axioms Binary14.Route.Search.classification
#print axioms Binary14.Route.same_result
#print axioms Binary14.Route.same_tally
#print axioms Binary14.Route.adjacent_output
#print axioms Binary14.Route.fixed_complete
#print axioms Binary14.Route.file_universal
#print axioms Binary14.Route.interpreter
#print axioms Binary14.Route.halt_times
#print axioms Binary14.Route.Example.output
#print axioms Binary14.Route.Example.visits
#print axioms Binary14.Route.Example.exact_time
#print axioms Binary14.Variant.result_universal
#print axioms Binary14.Compact.simulates
#print axioms Binary14.Compact.universal
#print axioms Binary14.Compact.variants
#print axioms Binary14.Compact.interpreter
#print axioms Binary14.Compact.one_state_program_cells
#print axioms Binary14.Compact.input_length
#print axioms Binary14.Compact.exported
#print axioms Binary14.Compact.exported_size
#print axioms Binary14.Compact.file_universal
#print axioms Binary14.Compact.file_measures
#print axioms Binary14.Compact.run_correct
#print axioms Binary14.Motion.exact_steps
#print axioms Binary14.Motion.run_correct
#print axioms Binary14.Motion.Example.steps
#print axioms Binary14.Compact.Example.sizes
#print axioms Binary14.Compact.Example.two
#print axioms Binary14.Poly.simulates
#print axioms Binary14.Poly.halts
#print axioms Binary14.Poly.universal
#print axioms Binary14.Poly.linear_input
#print axioms Binary14.Poly.polynomial
#print axioms Binary14.Poly.time
#print axioms Binary14.Poly.input_primrec
#print axioms Binary14.Poly.read_primrec
#print axioms Binary14.Poly.readD_primrec
#print axioms Binary14.Poly.label_count
#print axioms Binary14.Poly.length_eq
#print axioms Binary14.Poly.run_correct
#print axioms Binary14.Poly.packets_correct
#print axioms Binary14.Route.same_monitor
#print axioms Binary14.Route.monitor_time
#print axioms Binary14.Compact.Rules.trace
#print axioms Binary14.Poly.full_trace
#print axioms Binary14.Poly.with_reader
#print axioms Binary14.Poly.reader_primrec
#print axioms Binary14.Poly.checkpoint_next
#print axioms Binary14.Poly.timed_reader
#print axioms Binary14.Poly.predict_correct
#print axioms Binary14.Poly.inspect_correct
#print axioms Binary14.Watch.Recorder.follows
#print axioms Binary14.Watch.Recorder.projects
#print axioms Binary14.Poly.recorded_output
#print axioms Binary14.Poly.recorded_answer
#print axioms Binary14.Poly.record_correct
#print axioms Binary14.Poly.record_eq
#print axioms Binary14.Poly.Example.sweep_forever
#print axioms Binary14.Poly.Example.sweep_trace
#print axioms Binary14.Poly.Example.one_record
#print axioms Binary14.Poly.Example.thirteen
#print axioms Binary14.Poly.Example.by_source
#print axioms Binary14.Poly.Example.by_packets
#print axioms Binary14.Poly.Example.self_correct
#print axioms Binary14.Reduce.Plan.checked
#print axioms Binary14.Reduce.Plan.Valid.simulates
#print axioms Binary14.Reduce.Plan.Valid.run
#print axioms Binary14.Reduce.Plan.Valid.lift
#print axioms Binary14.Reduce.Plan.Valid.measures
#print axioms Binary14.Reduce.Plan.Valid.packets_correct
#print axioms Binary14.Reduce.valid
#print axioms Binary14.Reduce.depth_le
#print axioms Binary14.Reduce.Numeric.program_le
#print axioms Binary14.Reduce.Numeric.exported
#print axioms Binary14.Reduce.Numeric.exported_size
#print axioms Binary14.Reduce.Numeric.file_universal
#print axioms Binary14.Reduce.Numeric.file_primrec
#print axioms Binary14.Reduce.Numeric.interpreter
#print axioms Binary14.Reduce.Numeric.run_correct
#print axioms Binary14.Reduce.Numeric.packets_correct
#print axioms Binary14.Reduce.Numeric.output
#print axioms Binary14.Reduce.Decision.word_le
#print axioms Binary14.Reduce.Decision.file_linear
#print axioms Binary14.Reduce.Decision.bound_le
#print axioms Binary14.Reduce.Decision.polynomial
#print axioms Binary14.Reduce.Decision.file_time
#print axioms Binary14.Reduce.Decision.exported
#print axioms Binary14.Reduce.Decision.exported_size
#print axioms Binary14.Reduce.Decision.file_universal
#print axioms Binary14.Reduce.Decision.file_primrec
#print axioms Binary14.Reduce.Decision.run_correct
#print axioms Binary14.Reduce.Decision.packets_correct
#print axioms Binary14.Reduce.Decision.output
#print axioms Binary14.Reduce.Example.two
#print axioms Binary14.Reduce.Example.bit
#print axioms Binary14.Reduce.Example.self
#print axioms Binary14.Solo.Controller.one
#print axioms Binary14.Solo.Controller.halt
#print axioms Binary14.Solo.packet_simulation
#print axioms Binary14.Solo.complete
#print axioms Binary14.Solo.file_universal
#print axioms Binary14.Solo.file_primrec
#print axioms Binary14.Solo.file_time
#print axioms Binary14.Solo.file_linear
#print axioms Binary14.Solo.polynomial
#print axioms Binary14.Solo.exported_size
#print axioms Binary14.Solo.clock_correct
#print axioms Binary14.Solo.run_correct
#print axioms Binary14.Solo.packets_correct
#print axioms Binary14.Solo.output
#print axioms Binary14.Solo.Example.bit
#print axioms Binary14.Solo.Example.self
#print axioms Binary14.Dense.ask_eq
#print axioms Binary14.Dense.expose
#print axioms Binary14.Dense.area_bound
#print axioms Binary14.Dense.ink_bound
#print axioms Binary14.Dense.scale_bound
#print axioms Binary14.Dense.period_bound
#print axioms Binary14.Dense.program_bound
#print axioms Binary14.Dense.data_bound
#print axioms Binary14.Dense.Numeric.exported
#print axioms Binary14.Dense.Numeric.exported_size
#print axioms Binary14.Dense.Numeric.file_universal
#print axioms Binary14.Dense.Numeric.file_primrec
#print axioms Binary14.Dense.Numeric.interpreter
#print axioms Binary14.Dense.Numeric.run_correct
#print axioms Binary14.Dense.Numeric.packets_correct
#print axioms Binary14.Dense.Numeric.output
#print axioms Binary14.Dense.Decision.exported
#print axioms Binary14.Dense.Decision.exported_size
#print axioms Binary14.Dense.Decision.file_universal
#print axioms Binary14.Dense.Decision.linear
#print axioms Binary14.Dense.Decision.file_time
#print axioms Binary14.Dense.Decision.packets_correct
#print axioms Binary14.Dense.Decision.output
#print axioms Binary14.Dense.solo_polynomial
#print axioms Binary14.Dense.poly_polynomial
#print axioms Binary14.Dense.solo_correct
#print axioms Binary14.Dense.poly_correct
#print axioms Binary14.Dense.solo_primrec
#print axioms Binary14.Dense.poly_primrec
#print axioms Binary14.Dense.Example.two
#print axioms Binary14.Dense.Example.bit
#print axioms Binary14.Dense.Example.one
#print axioms Binary14.Dense.Example.self
#print axioms Binary14.Dense.Example.measured
#print axioms Binary14.Result.universal
#print axioms Binary14.Result.functional_universality
#print axioms Binary14.Result.shared_interpreter
#print axioms Binary14.Result.Repeat.universal
#print axioms Binary14.Result.one_block_interpreter
#print axioms Binary14.Observe.full_trace
#print axioms Binary14.Observe.read_independent
#print axioms Binary14.Observe.read_primrec
#print axioms Binary14.Observe.repeated_trace
#print axioms Binary14.Observe.counted_trace
#print axioms Binary14.Observe.events_primrec
#print axioms Binary14.Observe.sample_primrec
#print axioms Binary14.Observe.counted_repeated
#print axioms Binary14.Access.packed_bit
#print axioms Binary14.Access.program_read
#print axioms Binary14.Access.first_row
#print axioms Binary14.Access.length
#print axioms Binary14.Access.read
#print axioms Binary14.Fixed.lengths
#print axioms Binary14.Fixed.input_length
#print axioms Binary14.Fixed.self_simulation
#print axioms Binary14.Fixed.complete
#print axioms Binary14.Fixed.interpreter
#print axioms Binary14.Fixed.universal
#print axioms Binary14.Fixed.all_counts
#print axioms Binary14.Fixed.output_length
#print axioms Binary14.Fixed.trace
#print axioms Binary14.Fixed.reader_length
#print axioms Binary14.Fixed.reader_cell
#print axioms Binary14.Fixed.Example.six
#print axioms Binary14.Fixed.Example.least
#print axioms Binary14.Fixed.Example.seven
#print axioms Binary14.Fixed.Example.padded
#print axioms Binary14.Observe.padded
#print axioms Binary14.Observe.unpadded
#print axioms Binary14.Observe.tally_output
#print axioms Binary14.Fixed.tally_output
#print axioms Binary14.Fixed.counter_universal
#print axioms Binary14.Fixed.counter_interpreter
#print axioms Binary14.Fixed.run_correct
#print axioms Binary14.Fixed.wrapped_output
#print axioms Binary14.Fixed.wrapped_diverges
#print axioms Binary14.Result.run_correct
#print axioms Binary14.Result.Example.thirteen
#print axioms Binary14.Example.sample_steps
#print axioms Grill13.universal
#print axioms Grill13.fixed_program_complete
#print axioms Binary14.Boundary.count
#print axioms Binary14.Boundary.distinct
#print axioms Binary14.Boundary.instruction
#print axioms Binary14.Boundary.respects
#print axioms Binary14.Boundary.measurements
#print axioms Binary14.Boundary.same_result
#print axioms Binary14.Boundary.same_tally
#print axioms Binary14.Boundary.fixed_complete
#print axioms Binary14.Boundary.interpreter
#print axioms Binary14.Boundary.restore_primrec
#print axioms Binary14.Boundary.adjust_primrec
#print axioms Binary14.Boundary.file_universal
#print axioms Binary14.Boundary.file_interpreter
#print axioms Binary14.Boundary.decision
#print axioms Binary14.Boundary.differences
#print axioms Binary14.Boundary.bound
#print axioms Binary14.Boundary.solo_polynomial
#print axioms Binary14.Boundary.poly_polynomial
#print axioms Binary14.Boundary.Example.exact_time
#print axioms Binary14.Boundary.Example.visits

#print FourFive.table
#print FourFive.start
#print FourFive.compute
#print FourFive.measure
#check FourFive.dimensions
#check FourFive.halting_instruction
#check FourFive.no_blank
#check FourFive.simulates
#check FourFive.halts_iff
#check FourFive.universal
#check FourFive.word_primrec
#check FourFive.interpreter
#check FourFive.functional_universality
#check FourFive.words_complete
#check FourFive.halting_undecidable
#check FourFive.Example.exact_time
#print axioms FourFive.dimensions
#print axioms FourFive.halting_instruction
#print axioms FourFive.clean
#print axioms FourFive.simulates
#print axioms FourFive.halts_iff
#print axioms FourFive.universal
#print axioms FourFive.word_primrec
#print axioms FourFive.interpreter
#print axioms FourFive.functional_universality
#print axioms FourFive.words_complete
#print axioms FourFive.halting_undecidable
#print axioms FourFive.Example.visits
#print axioms FourFive.Example.exact_time

#print Binary13.table
#check Binary13.dimensions
#check Binary13.halting_instruction
#check Binary13.Example.visits
#check Binary13.Example.exact_time
#check Binary13.Example.encoded
#check Binary13.Example.cyclic_time
#check Binary13.realizable
#check Binary13.simulates
#check Binary13.universal
#check Binary13.first_bit
#check Binary13.word_primrec
#check Binary13.fixed_program_complete
#check Binary13.words_complete
#check Binary13.halting_complete
#check Binary13.halting_undecidable
#print axioms Binary13.Example.visits
#print axioms Binary13.Example.exact_time
#print axioms Binary13.Example.cyclic_time
#print axioms Binary13.realizable
#print axioms Binary13.simulates
#print axioms Binary13.universal
#print axioms Binary13.word_primrec
#print axioms Binary13.fixed_program_complete
#print axioms Binary13.words_complete
#print axioms Binary13.halting_undecidable
