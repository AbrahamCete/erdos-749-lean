import Erdos749
import Lean

open AdditiveCombinatorics Pointwise Erdos749 Filter Lean

-- This definitional-equality test deliberately checks the exact target, not its truth.
example : erdos_749 = (∀ ε > (0 : ℝ),
    ∃ A : Set ℕ, 1 - ε ≤ Set.lowerDensity (A + A) ∧
    ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1: ℝ)))) := rfl

#check Erdos749.positive_iff_growth
#check Erdos749.Packets.graph_selection
#check Erdos749.Packets.power_gap_witness
#check Erdos749.Width.rank_budget
#check Erdos749.cap_five
#check Erdos749.cap_seven
#check Erdos749.frequently_eight
#check Erdos749.witness_obstruction
#print axioms Erdos749.certificate
#print axioms Erdos749.uniform_split
#print axioms Erdos749.uniform_logarithmic
#print axioms Erdos749.payment_limsup
#print axioms Erdos749.ordered_cap
#print axioms Erdos749.cap_five
#print axioms Erdos749.cap_seven
#print axioms Erdos749.frequently_eight
#print axioms Erdos749.witness_obstruction
#print axioms Erdos749.uniform_hole_tail
#print axioms Erdos749.high_density_tradeoff
#print axioms Erdos749.cofinite_eight
#print axioms Erdos749.positive_iff_growth
#print axioms Erdos749.Width.rank_budget
#print axioms Erdos749.Width.positive_forces_rank
#print axioms Erdos749.Width.finite_width_zero
#print axioms Erdos749.Packets.graph_selection
#print axioms Erdos749.Packets.extend_packet
#print axioms Erdos749.Packets.recurrent_peaks
#print axioms Erdos749.Packets.power_gap_witness
#print axioms Erdos749.Angular.Five.limited
#print axioms Erdos749.Angular.Seven.limited
#check Erdos749.Angular.pressure_uniform
#check Erdos749.cap_five_angular
#check Erdos749.cap_seven_angular
#check Erdos749.near_full_eight
#check Erdos749.hole_six
#check Erdos749.hole_eight
#print axioms Erdos749.Angular.pressure_uniform
#print axioms Erdos749.cap_five_angular
#print axioms Erdos749.cap_seven_angular
#print axioms Erdos749.near_full_eight
#print axioms Erdos749.hole_six
#print axioms Erdos749.hole_eight
#check Erdos749.Abel.five
#check Erdos749.Abel.seven
#check Erdos749.Abel.arc_five
#check Erdos749.Abel.arc_seven
#print axioms Erdos749.Abel.five
#print axioms Erdos749.Abel.seven
#print axioms Erdos749.Abel.arc_five
#print axioms Erdos749.Abel.arc_seven
#check Erdos749.Angular.pressure_window
#check Erdos749.five_windows
#check Erdos749.seven_windows
#check Erdos749.window_hole_tail
#check Erdos749.angular_high_density
#print axioms Erdos749.Angular.pressure_window
#print axioms Erdos749.five_windows
#print axioms Erdos749.seven_windows
#print axioms Erdos749.window_hole_tail
#print axioms Erdos749.angular_high_density
#check Erdos749.prefix_dichotomy
#check Erdos749.upper_gap_seven
#check Erdos749.upper_density_one
#check Erdos749.lower_high_density
#check Erdos749.near_full_positive_tail
#print axioms Erdos749.prefix_dichotomy
#print axioms Erdos749.upper_gap_seven
#print axioms Erdos749.upper_density_one
#print axioms Erdos749.lower_high_density
#print axioms Erdos749.near_full_positive_tail
#print axioms Erdos749.Packets.Lift.digit_covers
#print axioms Erdos749.Packets.Lift.inflate_bound
#print axioms Erdos749.Packets.Lift.mixed_bound
#check Erdos749.Packets.Clusters.index_schedule
#check Erdos749.Packets.Clusters.finite_geometric
#check Erdos749.Packets.Clusters.finite_loglog
#check Erdos749.Packets.Clusters.infinite_loglog
#print axioms Erdos749.Packets.Clusters.index_schedule
#print axioms Erdos749.Packets.Clusters.finite_geometric
#print axioms Erdos749.Packets.Clusters.finite_loglog
#print axioms Erdos749.Packets.Clusters.infinite_loglog
#check Erdos749.Width.Blocks.mass_floor
#check Erdos749.Width.Blocks.mass_ceiling
#check Erdos749.Width.Blocks.product_budget
#check Erdos749.Width.Blocks.product_rank
#check Erdos749.Width.Blocks.positive_forces_exponential_width
#check Erdos749.Width.Blocks.positive_forces_exponential_rank
#print axioms Erdos749.Width.Blocks.mass_floor
#print axioms Erdos749.Width.Blocks.mass_ceiling
#print axioms Erdos749.Width.Blocks.product_budget
#print axioms Erdos749.Width.Blocks.product_rank
#print axioms Erdos749.Width.Blocks.positive_forces_exponential_width
#print axioms Erdos749.Width.Blocks.positive_forces_exponential_rank
#check Erdos749.Projection.projection_split
#check Erdos749.Projection.finite_projection
#check Erdos749.Projection.density_zero
#check Erdos749.Projection.residue_obstruction
#check Erdos749.Projection.comparable_subpower
#check Erdos749.Projection.comparable_zero
#check Erdos749.Projection.truncation_subpower
#check Erdos749.Projection.truncation_zero
#print axioms Erdos749.Projection.projection_split
#print axioms Erdos749.Projection.finite_projection
#print axioms Erdos749.Projection.density_zero
#print axioms Erdos749.Projection.residue_obstruction
#print axioms Erdos749.Projection.comparable_subpower
#print axioms Erdos749.Projection.comparable_zero
#print axioms Erdos749.Projection.truncation_subpower
#print axioms Erdos749.Projection.truncation_zero
#check Erdos749.Projection.translate_split
#check Erdos749.Projection.branch_subexponential
#check Erdos749.Projection.hierarchy_subpower
#check Erdos749.Projection.division_subpower
#check Erdos749.Projection.division_zero
#check Erdos749.Projection.finite_window
#check Erdos749.Projection.relative_rate
#check Erdos749.Projection.syndetic_innovation
#check Erdos749.Projection.relative_zero
#check Erdos749.Projection.absolute_zero
#print axioms Erdos749.Projection.translate_split
#print axioms Erdos749.Projection.branch_subexponential
#print axioms Erdos749.Projection.hierarchy_subpower
#print axioms Erdos749.Projection.division_subpower
#print axioms Erdos749.Projection.division_zero
#print axioms Erdos749.Projection.finite_window
#print axioms Erdos749.Projection.relative_rate
#print axioms Erdos749.Projection.syndetic_innovation
#print axioms Erdos749.Projection.relative_zero
#print axioms Erdos749.Projection.absolute_zero
#check Erdos749.Affine.slope_rate
#check Erdos749.Affine.trace_bound
#check Erdos749.Affine.line_chain
#check Erdos749.Affine.finite_affine
#check Erdos749.Affine.syndetic_affine
#check Erdos749.Affine.affine_zero
#print axioms Erdos749.Affine.slope_rate
#print axioms Erdos749.Affine.trace_bound
#print axioms Erdos749.Affine.line_chain
#print axioms Erdos749.Affine.finite_affine
#print axioms Erdos749.Affine.syndetic_affine
#print axioms Erdos749.Affine.affine_zero
#check Erdos749.Affine.improves
#check Erdos749.Affine.finite_growth
#check Erdos749.Affine.finite_peak
#check Erdos749.Affine.entropy_identity
#check Erdos749.Affine.prefix_entropy
#check Erdos749.Affine.bounded_innovation_subpower
#print axioms Erdos749.Affine.improves
#print axioms Erdos749.Affine.finite_growth
#print axioms Erdos749.Affine.finite_peak
#print axioms Erdos749.Affine.entropy_identity
#print axioms Erdos749.Affine.prefix_entropy
#print axioms Erdos749.Affine.bounded_innovation_subpower
#check Erdos749.Cube.finite_choice
#check Erdos749.Cube.cube_selection
#check Erdos749.Cube.prime_series
#check Erdos749.Cube.layer_size
#check Erdos749.Cube.affine_cascade
#print axioms Erdos749.Cube.finite_choice
#print axioms Erdos749.Cube.cube_selection
#print axioms Erdos749.Cube.prime_series
#print axioms Erdos749.Cube.layer_size
#print axioms Erdos749.Cube.affine_cascade
#check Erdos749.Multiplicative.product_loss
#print axioms Erdos749.Multiplicative.product_loss
#check Erdos749.Multiplicative.tensor_loss
#check Erdos749.Multiplicative.tree_loss
#print axioms Erdos749.Multiplicative.tensor_loss
#print axioms Erdos749.Multiplicative.tree_loss
#check Erdos749.Dyadic.supply
#check Erdos749.Dyadic.fast_sidon
#print axioms Erdos749.Dyadic.supply
#print axioms Erdos749.Dyadic.fast_sidon
#check Erdos749.Dyadic.rank_height
#check Erdos749.Dyadic.dilation_bound
#check Erdos749.Dyadic.upper_prefix
#check Erdos749.Dyadic.sharp_menu
#print axioms Erdos749.Dyadic.rank_height
#print axioms Erdos749.Dyadic.dilation_bound
#print axioms Erdos749.Dyadic.upper_prefix
#print axioms Erdos749.Dyadic.sharp_menu
#check Erdos749.Projection.footprint_budget
#check Erdos749.Projection.many_footprints
#check Erdos749.Projection.toll_budget
#check Erdos749.Projection.envelope_summable
#check Erdos749.Projection.residue_summable
#check Erdos749.Projection.residue_escape
#check Erdos749.Projection.sparse_moduli_zero
#print axioms Erdos749.Projection.footprint_budget
#print axioms Erdos749.Projection.many_footprints
#print axioms Erdos749.Projection.toll_budget
#print axioms Erdos749.Projection.envelope_summable
#print axioms Erdos749.Projection.residue_summable
#print axioms Erdos749.Projection.residue_escape
#print axioms Erdos749.Projection.sparse_moduli_zero
#check Erdos749.Janson.avoidance
#check Erdos749.Janson.budgeted
#check Erdos749.Mixed.choice
#check Erdos749.Mixed.good.hard
#check Erdos749.Mixed.lower
#check Erdos749.Mixed.upper
#check Erdos749.Mixed.hard_stage
#check Erdos749.Mixed.hostile_prefix
#check Erdos749.Mixed.response
#check Erdos749.Mixed.minimax
#check Erdos749.Mixed.sharp_order
#check Erdos749.Mixed.equal_span
#check Erdos749.Mixed.power_gap
#check Erdos749.Mixed.extend
#check Erdos749.Mixed.sharp_fresh
#check Erdos749.Mixed.calibrated.fresh
#check Erdos749.Mixed.power_fresh
#print axioms Erdos749.Janson.avoidance
#print axioms Erdos749.Janson.budgeted
#print axioms Erdos749.Mixed.choice
#print axioms Erdos749.Mixed.good.hard
#print axioms Erdos749.Mixed.lower
#print axioms Erdos749.Mixed.upper
#print axioms Erdos749.Mixed.hard_stage
#print axioms Erdos749.Mixed.hostile_prefix
#print axioms Erdos749.Mixed.response
#print axioms Erdos749.Mixed.minimax
#print axioms Erdos749.Mixed.sharp_order
#print axioms Erdos749.Mixed.equal_span
#print axioms Erdos749.Mixed.power_gap
#print axioms Erdos749.Mixed.extend
#print axioms Erdos749.Mixed.sharp_fresh
#print axioms Erdos749.Mixed.calibrated.fresh
#print axioms Erdos749.Mixed.power_fresh
#check Erdos749.Mixed.arbitrary_old
#check Erdos749.Mixed.arbitrary_interval
#print axioms Erdos749.Mixed.arbitrary_old
#print axioms Erdos749.Mixed.arbitrary_interval
#check Erdos749.FiniteTest.realize
#check Erdos749.FiniteTest.at_fixed_cost
#check Erdos749.FiniteTest.finite_iff
#check Erdos749.FiniteTest.negation_iff
#check Erdos749.FiniteTest.diagonal_iff
#check Erdos749.FiniteTest.uniform_iff
#check Erdos749.FiniteTest.basis_supplies_749
#check Erdos749.FiniteTest.erdos_turan_guard
#print axioms Erdos749.FiniteTest.realize
#print axioms Erdos749.FiniteTest.at_fixed_cost
#print axioms Erdos749.FiniteTest.finite_iff
#print axioms Erdos749.FiniteTest.negation_iff
#print axioms Erdos749.FiniteTest.diagonal_iff
#print axioms Erdos749.FiniteTest.uniform_iff
#print axioms Erdos749.FiniteTest.basis_supplies_749
#print axioms Erdos749.FiniteTest.erdos_turan_guard
#check Erdos749.Label.Model.short
#check Erdos749.Label.frequency
#check Erdos749.Label.coded.one
#check Erdos749.Label.sparse_peaks
#check Erdos749.Label.windows
#check Erdos749.Label.log_zero
#check Erdos749.Label.lower_zero
#check Erdos749.Label.product
#check Erdos749.Label.carried
#check Erdos749.Label.digit_model
#check Erdos749.Label.Model.pullback
#check Erdos749.Label.radix_zero
#check Erdos749.Label.colored.cover
#check Erdos749.Label.slopeCopy.cover
#check Erdos749.Label.colors_zero
#check Erdos749.Label.slopes_zero
#print axioms Erdos749.Label.Model.short
#print axioms Erdos749.Label.frequency
#print axioms Erdos749.Label.coded.one
#print axioms Erdos749.Label.sparse_peaks
#print axioms Erdos749.Label.windows
#print axioms Erdos749.Label.log_zero
#print axioms Erdos749.Label.lower_zero
#print axioms Erdos749.Label.product
#print axioms Erdos749.Label.carried
#print axioms Erdos749.Label.digit_model
#print axioms Erdos749.Label.Model.pullback
#print axioms Erdos749.Label.radix_zero
#print axioms Erdos749.Label.colored.cover
#print axioms Erdos749.Label.slopeCopy.cover
#print axioms Erdos749.Label.colors_zero
#print axioms Erdos749.Label.slopes_zero
#check Erdos749.Trap.compatible.test
#check Erdos749.Trap.host
#check Erdos749.Trap.local_bound
#check Erdos749.Trap.obstruction
#check Erdos749.Trap.words_compatible
#check Erdos749.Trap.words_many
#check Erdos749.Trap.words_cap
#check Erdos749.Trap.sharp_bounded
#check Erdos749.Trap.below_four
#check Erdos749.Trap.threshold
#check Erdos749.Trap.valleys
#check Erdos749.Trap.desired.zero
#check Erdos749.Trap.desired.unbounded
#print axioms Erdos749.Trap.compatible.test
#print axioms Erdos749.Trap.host
#print axioms Erdos749.Trap.local_bound
#print axioms Erdos749.Trap.obstruction
#print axioms Erdos749.Trap.words_compatible
#print axioms Erdos749.Trap.words_many
#print axioms Erdos749.Trap.words_cap
#print axioms Erdos749.Trap.sharp_bounded
#print axioms Erdos749.Trap.below_four
#print axioms Erdos749.Trap.threshold
#print axioms Erdos749.Trap.valleys
#print axioms Erdos749.Trap.desired.zero
#print axioms Erdos749.Trap.desired.unbounded
#check Erdos749.Trap.entropy
#check Erdos749.Trap.inevitable
#check Erdos749.Trap.warehouse_cap
#check Erdos749.Trap.frozen
#check Erdos749.Trap.fast_threshold
#check Erdos749.Trap.legal_closed
#check Erdos749.Trap.generic
#check Erdos749.Trap.generic_push
#check Erdos749.Trap.generic_walls
#check Erdos749.Trap.generic_clusters
#check Erdos749.Trap.simultaneous
#check Erdos749.Trap.generic_eighth
#check Erdos749.Trap.generic_test
#check Erdos749.Trap.meagre
#check Erdos749.Trap.at_four
#print axioms Erdos749.Trap.entropy
#print axioms Erdos749.Trap.inevitable
#print axioms Erdos749.Trap.warehouse_cap
#print axioms Erdos749.Trap.frozen
#print axioms Erdos749.Trap.fast_threshold
#print axioms Erdos749.Trap.legal_closed
#print axioms Erdos749.Trap.generic
#print axioms Erdos749.Trap.generic_push
#print axioms Erdos749.Trap.generic_walls
#print axioms Erdos749.Trap.generic_clusters
#print axioms Erdos749.Trap.simultaneous
#print axioms Erdos749.Trap.generic_eighth
#print axioms Erdos749.Trap.generic_test
#print axioms Erdos749.Trap.meagre
#print axioms Erdos749.Trap.at_four
#check Erdos749.Trap.extend_cap
#check Erdos749.Trap.transfer
#check Erdos749.Trap.extend_density
#check Erdos749.Trap.complete_prefix
#check Erdos749.Trap.empty_or_dense
#check Erdos749.Trap.dichotomy
#check Erdos749.Trap.dense_iff
#check Erdos749.Trap.frozen_iff
#print axioms Erdos749.Trap.extend_cap
#print axioms Erdos749.Trap.transfer
#print axioms Erdos749.Trap.extend_density
#print axioms Erdos749.Trap.complete_prefix
#print axioms Erdos749.Trap.empty_or_dense
#print axioms Erdos749.Trap.dichotomy
#print axioms Erdos749.Trap.dense_iff
#print axioms Erdos749.Trap.frozen_iff
#check Erdos749.Trap.detects.cost
#check Erdos749.Trap.detects.factorial_cost
#check Erdos749.Trap.sharp_reach
#print axioms Erdos749.Trap.detects.cost
#print axioms Erdos749.Trap.detects.factorial_cost
#print axioms Erdos749.Trap.sharp_reach
#check Erdos749.Trap.Flag.selected.mixed
#check Erdos749.Trap.Flag.growth
#check Erdos749.Trap.Flag.wide
#check Erdos749.Trap.Flag.frozen
#check Erdos749.Trap.Flag.gap
#check Erdos749.Trap.Flag.generic_tests
#check Erdos749.Trap.Flag.sidon_rate
#check Erdos749.Trap.Flag.above_threshold
#check Erdos749.Trap.Flag.dense_rate
#check Erdos749.Trap.Flag.generic_rate
#check Erdos749.Trap.Flag.residual
#check Erdos749.Trap.Flag.at_four
#check Erdos749.Trap.Flag.near_full
#print axioms Erdos749.Trap.Flag.selected.mixed
#print axioms Erdos749.Trap.Flag.growth
#print axioms Erdos749.Trap.Flag.wide
#print axioms Erdos749.Trap.Flag.frozen
#print axioms Erdos749.Trap.Flag.gap
#print axioms Erdos749.Trap.Flag.generic_tests
#print axioms Erdos749.Trap.Flag.sidon_rate
#print axioms Erdos749.Trap.Flag.above_threshold
#print axioms Erdos749.Trap.Flag.dense_rate
#print axioms Erdos749.Trap.Flag.generic_rate
#print axioms Erdos749.Trap.Flag.residual
#print axioms Erdos749.Trap.Flag.at_four
#print axioms Erdos749.Trap.Flag.near_full
#check Erdos749.Trap.Fourth.peel
#check Erdos749.Trap.Fourth.choice
#check Erdos749.Trap.Fourth.sample
#check Erdos749.Trap.Fourth.frozen
#check Erdos749.Trap.Fourth.sharp
#check Erdos749.Trap.Fourth.generic_lower
#check Erdos749.Trap.Fourth.on_calendar
#check Erdos749.Trap.Fourth.generic_match
#check Erdos749.Trap.Fourth.matching_pair
#print axioms Erdos749.Trap.Fourth.peel
#print axioms Erdos749.Trap.Fourth.choice
#print axioms Erdos749.Trap.Fourth.sample
#print axioms Erdos749.Trap.Fourth.frozen
#print axioms Erdos749.Trap.Fourth.sharp
#print axioms Erdos749.Trap.Fourth.generic_lower
#print axioms Erdos749.Trap.Fourth.on_calendar
#print axioms Erdos749.Trap.Fourth.generic_match
#print axioms Erdos749.Trap.Fourth.matching_pair
#check Erdos749.Trap.Amp.upper
#check Erdos749.Trap.Amp.generic_rate
#check Erdos749.Trap.Amp.at_four
#check Erdos749.Trap.Amp.both
#check Erdos749.Trap.Amp.peaks
#print axioms Erdos749.Trap.Amp.upper
#print axioms Erdos749.Trap.Amp.generic_rate
#print axioms Erdos749.Trap.Amp.at_four
#print axioms Erdos749.Trap.Amp.both
#print axioms Erdos749.Trap.Amp.peaks
#check Erdos749.Trap.Partner.partner
#check Erdos749.Trap.Partner.polynomial
#check Erdos749.Trap.Partner.linear
#check Erdos749.Trap.Partner.below_four
#print axioms Erdos749.Trap.Partner.partner
#print axioms Erdos749.Trap.Partner.polynomial
#print axioms Erdos749.Trap.Partner.linear
#print axioms Erdos749.Trap.Partner.below_four
#check Erdos749.Trap.Envelope.windows
#check Erdos749.Trap.Envelope.uniform
#check Erdos749.Trap.Envelope.superpolynomial
#check Erdos749.Trap.Envelope.threshold
#print axioms Erdos749.Trap.Envelope.windows
#print axioms Erdos749.Trap.Envelope.uniform
#print axioms Erdos749.Trap.Envelope.superpolynomial
#print axioms Erdos749.Trap.Envelope.threshold
#check Erdos749.Trap.Envelope.linear_budget
#print axioms Erdos749.Trap.Envelope.linear_budget
#check Erdos749.Trap.Partner.family
#check Erdos749.Trap.Partner.family_linear
#print axioms Erdos749.Trap.Partner.family
#print axioms Erdos749.Trap.Partner.family_linear

-- Select by module (not namespace) so that private auxiliaries are included.
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : ℕ := 0
  let mut count : ℕ := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Erdos749).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "disallowed dependency {ax} in {name}"
        count := count + 1
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Axiom whitelist passed: {count} declarations in {modules} project modules."
