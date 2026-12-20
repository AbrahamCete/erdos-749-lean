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

-- Wave 2: selected public results. The whitelist below includes every declaration.
#check Erdos749.Packed.growth
#check Erdos749.Packed.all_scales
#check Erdos749.Packed.complete
#check Erdos749.Packed.anchored
#print axioms Erdos749.Packed.growth
#print axioms Erdos749.Packed.all_scales
#print axioms Erdos749.Packed.complete
#print axioms Erdos749.Packed.anchored
#check Erdos749.Wide.certify_rate
#check Erdos749.Wide.full_20_262144
#check Erdos749.Wide.table
#print axioms Erdos749.Wide.certify_rate
#print axioms Erdos749.Wide.full_20_262144
#print axioms Erdos749.Wide.table
#check Erdos749.Shear.root_six
#check Erdos749.Shear.shell_theorem
#print axioms Erdos749.Shear.root_six
#print axioms Erdos749.Shear.shell_theorem
#check Erdos749.Tagged.power_growth
#check Erdos749.Tagged.beats_ratio
#print axioms Erdos749.Tagged.power_growth
#print axioms Erdos749.Tagged.beats_ratio
#check Erdos749.Coupled.power_growth
#check Erdos749.Coupled.uniform_growth
#check Erdos749.Coupled.beats_tagged
#check Erdos749.Coupled.cap_four
#print axioms Erdos749.Coupled.power_growth
#print axioms Erdos749.Coupled.uniform_growth
#print axioms Erdos749.Coupled.beats_tagged
#print axioms Erdos749.Coupled.cap_four
#check Erdos749.Split.two_clocks
#check Erdos749.Split.power_growth
#check Erdos749.Split.c_lower
#check Erdos749.Split.c_lt
#check Erdos749.Split.cap_four
#print axioms Erdos749.Split.two_clocks
#print axioms Erdos749.Split.power_growth
#print axioms Erdos749.Split.c_lower
#print axioms Erdos749.Split.c_lt
#print axioms Erdos749.Split.cap_four
#check Erdos749.Cascade.power_growth
#check Erdos749.Cascade.beats_coupled
#print axioms Erdos749.Cascade.power_growth
#print axioms Erdos749.Cascade.beats_coupled
#check Erdos749.Cascade.TwinBase.PairPlan.Valid.growth
#check Erdos749.Cascade.TwinBase.cap_six
#print axioms Erdos749.Cascade.TwinBase.PairPlan.Valid.growth
#print axioms Erdos749.Cascade.TwinBase.cap_six
#check Erdos749.Cascade.Tower.Valid.growth
#print axioms Erdos749.Cascade.Tower.Valid.growth
#check Erdos749.HarmonicTower.power_growth
#check Erdos749.HarmonicTower.explicit
#check Erdos749.HarmonicTower.asymptotic
#check Erdos749.HarmonicTower.beats_cascade
#check Erdos749.HarmonicTower.cap_sixteen
#print axioms Erdos749.HarmonicTower.power_growth
#print axioms Erdos749.HarmonicTower.explicit
#print axioms Erdos749.HarmonicTower.asymptotic
#print axioms Erdos749.HarmonicTower.beats_cascade
#print axioms Erdos749.HarmonicTower.cap_sixteen
#check Erdos749.Relay.Plan.growth
#check Erdos749.Relay.power_growth
#check Erdos749.Relay.logarithmic
#check Erdos749.Relay.asymptotic
#print axioms Erdos749.Relay.Plan.growth
#print axioms Erdos749.Relay.power_growth
#print axioms Erdos749.Relay.logarithmic
#print axioms Erdos749.Relay.asymptotic
#check Erdos749.Pulse.Plan.growth
#check Erdos749.Pulse.power_growth
#check Erdos749.Pulse.logarithmic
#print axioms Erdos749.Pulse.Plan.growth
#print axioms Erdos749.Pulse.power_growth
#print axioms Erdos749.Pulse.logarithmic
#check Erdos749.Angular.Dual.price
#check Erdos749.Angular.Dual.ceiling_gt
#check Erdos749.Angular.Dual.no_nine
#print axioms Erdos749.Angular.Dual.price
#print axioms Erdos749.Angular.Dual.ceiling_gt
#print axioms Erdos749.Angular.Dual.no_nine
#check Erdos749.Moment.low_threshold
#check Erdos749.Moment.high_threshold
#check Erdos749.Moment.rigid
#check Erdos749.Moment.quartic_min
#check Erdos749.Moment.linear_cap
#check Erdos749.Moment.interior_hull
#check Erdos749.Moment.readout_limit
#check Erdos749.Moment.one_fibre
#check Erdos749.Moment.no_separation
#check Erdos749.Moment.local_marginals
#print axioms Erdos749.Moment.low_threshold
#print axioms Erdos749.Moment.high_threshold
#print axioms Erdos749.Moment.rigid
#print axioms Erdos749.Moment.quartic_min
#print axioms Erdos749.Moment.linear_cap
#print axioms Erdos749.Moment.interior_hull
#print axioms Erdos749.Moment.readout_limit
#print axioms Erdos749.Moment.one_fibre
#print axioms Erdos749.Moment.no_separation
#print axioms Erdos749.Moment.local_marginals
#check Erdos749.Moment.Cubic.cap_nine
#check Erdos749.Moment.Cubic.nine_exact
#check Erdos749.Moment.Cubic.low
#check Erdos749.Moment.Cubic.high
#check Erdos749.Moment.Cubic.all_orders
#print axioms Erdos749.Moment.Cubic.cap_nine
#print axioms Erdos749.Moment.Cubic.nine_exact
#print axioms Erdos749.Moment.Cubic.low
#print axioms Erdos749.Moment.Cubic.high
#print axioms Erdos749.Moment.Cubic.all_orders
#check Erdos749.Moment.Joint.universal
#check Erdos749.Moment.Joint.joint_marginals
#check Erdos749.Moment.Joint.no_separation
#print axioms Erdos749.Moment.Joint.universal
#print axioms Erdos749.Moment.Joint.joint_marginals
#print axioms Erdos749.Moment.Joint.no_separation
#check Erdos749.Moment.Marked.threshold
#check Erdos749.Moment.Marked.log_holes
#check Erdos749.Moment.Marked.degree_six
#print axioms Erdos749.Moment.Marked.threshold
#print axioms Erdos749.Moment.Marked.log_holes
#print axioms Erdos749.Moment.Marked.degree_six
#check Erdos749.Moment.Exposure.concentrate
#check Erdos749.Moment.Exposure.lift
#check Erdos749.Moment.Exposure.soft_lift
#check Erdos749.Moment.Exposure.seven
#check Erdos749.Moment.Exposure.eleven
#check Erdos749.Moment.Exposure.all_orders
#check Erdos749.Moment.Exposure.low
#check Erdos749.Moment.Exposure.high
#check Erdos749.Moment.Exposure.criterion
#check Erdos749.Moment.Exposure.soft_low
#check Erdos749.Moment.Exposure.soft_high
#check Erdos749.Moment.Exposure.Local.no_density_certificate
#check Erdos749.Moment.Exposure.seven_no_density_certificate
#print axioms Erdos749.Moment.Exposure.concentrate
#print axioms Erdos749.Moment.Exposure.lift
#print axioms Erdos749.Moment.Exposure.soft_lift
#print axioms Erdos749.Moment.Exposure.seven
#print axioms Erdos749.Moment.Exposure.eleven
#print axioms Erdos749.Moment.Exposure.all_orders
#print axioms Erdos749.Moment.Exposure.low
#print axioms Erdos749.Moment.Exposure.high
#print axioms Erdos749.Moment.Exposure.criterion
#print axioms Erdos749.Moment.Exposure.soft_low
#print axioms Erdos749.Moment.Exposure.soft_high
#print axioms Erdos749.Moment.Exposure.Local.no_density_certificate
#print axioms Erdos749.Moment.Exposure.seven_no_density_certificate
#check Erdos749.Moment.Octa.Certificate.sound
#check Erdos749.Moment.Octa.Ready.dual
#check Erdos749.Moment.Octa.arbitrarily_small
#check Erdos749.Moment.Octa.no_eighth
#print axioms Erdos749.Moment.Octa.Certificate.sound
#print axioms Erdos749.Moment.Octa.Ready.dual
#print axioms Erdos749.Moment.Octa.arbitrarily_small
#print axioms Erdos749.Moment.Octa.no_eighth
#check Erdos749.Moment.Localize.feasible
#check Erdos749.Moment.Localize.Proof.sound
#check Erdos749.Moment.Localize.no_level_four
#print axioms Erdos749.Moment.Localize.feasible
#print axioms Erdos749.Moment.Localize.Proof.sound
#print axioms Erdos749.Moment.Localize.no_level_four
#check Erdos749.Moment.PowerDebt.local_price
#check Erdos749.Moment.PowerDebt.pointwise
#check Erdos749.Moment.PowerDebt.quarter
#print axioms Erdos749.Moment.PowerDebt.local_price
#print axioms Erdos749.Moment.PowerDebt.pointwise
#print axioms Erdos749.Moment.PowerDebt.quarter
#check Erdos749.Moment.SevenDebt.Seven.pointwise
#check Erdos749.Moment.SevenDebt.pivot
#check Erdos749.Moment.SevenDebt.tradeoff
#check Erdos749.Moment.SevenDebt.thirteen
#print axioms Erdos749.Moment.SevenDebt.Seven.pointwise
#print axioms Erdos749.Moment.SevenDebt.pivot
#print axioms Erdos749.Moment.SevenDebt.tradeoff
#print axioms Erdos749.Moment.SevenDebt.thirteen

-- Wave 2: two-ended colouring.
#check Erdos749.Duet.Plan.growth
#check Erdos749.Duet.power_growth
#check Erdos749.Duet.beats_pulse
#check Erdos749.Duet.logarithmic
#print axioms Erdos749.Duet.Plan.growth
#print axioms Erdos749.Duet.power_growth
#print axioms Erdos749.Duet.beats_pulse
#print axioms Erdos749.Duet.logarithmic

-- Wave 2: the diagonal and the Cesàro local degree threshold.
#check Erdos749.Moment.Prism.tiles
#check Erdos749.Moment.Prism.criterion
#check Erdos749.Moment.Prism.low
#check Erdos749.Moment.Prism.high
#check Erdos749.Moment.Prism.cap_eight
#check Erdos749.Moment.Prism.pointwise
#check Erdos749.Moment.Prism.not_local
#print axioms Erdos749.Moment.Prism.tiles
#print axioms Erdos749.Moment.Prism.criterion
#print axioms Erdos749.Moment.Prism.low
#print axioms Erdos749.Moment.Prism.high
#print axioms Erdos749.Moment.Prism.cap_eight
#print axioms Erdos749.Moment.Prism.pointwise
#print axioms Erdos749.Moment.Prism.not_local

-- Wave 2: level-four feasibility at the rounded ordered cap eight.
#check Erdos749.Moment.Shield.supply
#check Erdos749.Moment.Shield.for_budget
#check Erdos749.Moment.Shield.marked
#check Erdos749.Moment.Shield.Profile.even
#check Erdos749.Moment.Shield.feasible
#check Erdos749.Moment.Shield.Proof.sound
#check Erdos749.Moment.Shield.no_level_four
#print axioms Erdos749.Moment.Shield.supply
#print axioms Erdos749.Moment.Shield.for_budget
#print axioms Erdos749.Moment.Shield.marked
#print axioms Erdos749.Moment.Shield.Profile.even
#print axioms Erdos749.Moment.Shield.feasible
#print axioms Erdos749.Moment.Shield.Proof.sound
#print axioms Erdos749.Moment.Shield.no_level_four

-- Wave 2: two half-digit tests per row and three lower-end views.
#check Erdos749.Shard.Lens.no_triple
#check Erdos749.Shard.rows
#check Erdos749.Shard.publish
#print axioms Erdos749.Shard.Lens.no_triple
#print axioms Erdos749.Shard.rows
#print axioms Erdos749.Shard.publish
#check Erdos749.Trio.Plan.growth
#check Erdos749.Trio.power_growth
#check Erdos749.Trio.beats_duet
#check Erdos749.Trio.logarithmic
#print axioms Erdos749.Trio.Plan.growth
#print axioms Erdos749.Trio.power_growth
#print axioms Erdos749.Trio.beats_duet
#print axioms Erdos749.Trio.logarithmic

-- Wave 2: continuous rows, jumping virtual prime clocks at ordered cap four.
#check Erdos749.Glide.single
#check Erdos749.Glide.joint
#check Erdos749.Glide.Plan.rows
#check Erdos749.Glide.Plan.growth
#check Erdos749.Glide.power_growth
#check Erdos749.Glide.cap_four
#print axioms Erdos749.Glide.single
#print axioms Erdos749.Glide.joint
#print axioms Erdos749.Glide.Plan.rows
#print axioms Erdos749.Glide.Plan.growth
#print axioms Erdos749.Glide.power_growth
#print axioms Erdos749.Glide.cap_four

-- Wave 2: degree-ten PSD on the full cap-eight ideal, with actual hole indicators.
#check Erdos749.Moment.Quint.supply
#check Erdos749.Moment.Quint.supported
#check Erdos749.Moment.Quint.square_five
#check Erdos749.Moment.Quint.characteristic
#check Erdos749.Moment.Quint.feasible
#check Erdos749.Moment.Quint.Level.hole
#check Erdos749.Moment.Quint.Proof.sound
#check Erdos749.Moment.Quint.no_gap
#print axioms Erdos749.Moment.Quint.supply
#print axioms Erdos749.Moment.Quint.supported
#print axioms Erdos749.Moment.Quint.square_five
#print axioms Erdos749.Moment.Quint.characteristic
#print axioms Erdos749.Moment.Quint.feasible
#print axioms Erdos749.Moment.Quint.Level.hole
#print axioms Erdos749.Moment.Quint.Proof.sound
#print axioms Erdos749.Moment.Quint.no_gap

-- Wave 2: projective cap-eight laws for growing patches of entire representation patterns.
#check Erdos749.Moment.Mosaic.projective
#check Erdos749.Moment.Mosaic.Stock.joint
#check Erdos749.Moment.Mosaic.growing
#check Erdos749.Moment.Mosaic.feasible
#check Erdos749.Moment.Mosaic.coherent
#check Erdos749.Moment.Mosaic.Proof.sound
#check Erdos749.Moment.Mosaic.no_gap
#check Erdos749.Moment.Mosaic.growing_no_gap
#print axioms Erdos749.Moment.Mosaic.projective
#print axioms Erdos749.Moment.Mosaic.Stock.joint
#print axioms Erdos749.Moment.Mosaic.growing
#print axioms Erdos749.Moment.Mosaic.feasible
#print axioms Erdos749.Moment.Mosaic.coherent
#print axioms Erdos749.Moment.Mosaic.Proof.sound
#print axioms Erdos749.Moment.Mosaic.no_gap
#print axioms Erdos749.Moment.Mosaic.growing_no_gap

-- Wave 2: the same projective patch functional is PSD through degree five.
#check Erdos749.Moment.Mosaic.square_five
#check Erdos749.Moment.Mosaic.inherit_quint
#check Erdos749.Moment.Mosaic.Level.five
#print axioms Erdos749.Moment.Mosaic.square_five
#print axioms Erdos749.Moment.Mosaic.inherit_quint
#print axioms Erdos749.Moment.Mosaic.Level.five

-- Wave 2: dyadic field mergers and random suffix translations, quadratic deficit.
#check Erdos749.Orchard.quadratic
#check Erdos749.Orchard.exchange
#check Erdos749.Orchard.curve
#check Erdos749.Orchard.Curve.price
#check Erdos749.Orchard.Curve.palette
#check Erdos749.Orchard.Stage.front_small
#check Erdos749.Orchard.Near.weld_count
#check Erdos749.Orchard.Band.single
#check Erdos749.Orchard.Band.near
#check Erdos749.Orchard.Far.price
#check Erdos749.Orchard.SmallKeys.moment
#check Erdos749.Orchard.Far.rare
#check Erdos749.Orchard.grant
#check Erdos749.Orchard.Kit.cap
#check Erdos749.Orchard.Kit.growth
#check Erdos749.Orchard.power_growth
#check Erdos749.Orchard.quadratic_deficit
#print axioms Erdos749.Orchard.quadratic
#print axioms Erdos749.Orchard.exchange
#print axioms Erdos749.Orchard.curve
#print axioms Erdos749.Orchard.Curve.price
#print axioms Erdos749.Orchard.Curve.palette
#print axioms Erdos749.Orchard.Stage.front_small
#print axioms Erdos749.Orchard.Near.weld_count
#print axioms Erdos749.Orchard.Band.single
#print axioms Erdos749.Orchard.Band.near
#print axioms Erdos749.Orchard.Far.price
#print axioms Erdos749.Orchard.SmallKeys.moment
#print axioms Erdos749.Orchard.Far.rare
#print axioms Erdos749.Orchard.grant
#print axioms Erdos749.Orchard.Kit.cap
#print axioms Erdos749.Orchard.Kit.growth
#print axioms Erdos749.Orchard.power_growth
#print axioms Erdos749.Orchard.quadratic_deficit

-- Wave 2: delayed H-ary prefix mergers and a joint-table moment on a short suffix.
#check Erdos749.Canopy.Shell.census
#check Erdos749.Canopy.Frame.eight
#check Erdos749.Canopy.price
#check Erdos749.Canopy.Frame.charge
#check Erdos749.Canopy.joint_tail
#check Erdos749.Canopy.Far.prefix_count
#check Erdos749.Canopy.rare
#check Erdos749.Canopy.grant
#check Erdos749.Canopy.Kit.cap
#check Erdos749.Canopy.Kit.growth
#check Erdos749.Canopy.power_growth
#check Erdos749.Canopy.sharp_scale
#check Erdos749.Canopy.explicit
#check Erdos749.Canopy.superpolynomial
#check Erdos749.Canopy.logarithmic
#print axioms Erdos749.Canopy.Shell.census
#print axioms Erdos749.Canopy.Frame.eight
#print axioms Erdos749.Canopy.price
#print axioms Erdos749.Canopy.Frame.charge
#print axioms Erdos749.Canopy.joint_tail
#print axioms Erdos749.Canopy.Far.prefix_count
#print axioms Erdos749.Canopy.rare
#print axioms Erdos749.Canopy.grant
#print axioms Erdos749.Canopy.Kit.cap
#print axioms Erdos749.Canopy.Kit.growth
#print axioms Erdos749.Canopy.power_growth
#print axioms Erdos749.Canopy.sharp_scale
#print axioms Erdos749.Canopy.explicit
#print axioms Erdos749.Canopy.superpolynomial
#print axioms Erdos749.Canopy.logarithmic

-- Wave 2: degree-six squares and growing cap-eight patches on stretched windows.
#check Erdos749.Moment.Sextet.Normal.same
#check Erdos749.Moment.Sextet.Size.assemble
#check Erdos749.Moment.Sextet.Ready.coercive
#check Erdos749.Moment.Sextet.square_six
#check Erdos749.Moment.Sextet.profile_price
#check Erdos749.Moment.Sextet.supply
#check Erdos749.Moment.Sextet.growing
#check Erdos749.Moment.Sextet.feasible
#check Erdos749.Moment.Sextet.Proof.sound
#check Erdos749.Moment.Sextet.growing_no_gap
#check Erdos749.Moment.Sextet.no_gap
#print axioms Erdos749.Moment.Sextet.Normal.same
#print axioms Erdos749.Moment.Sextet.Size.assemble
#print axioms Erdos749.Moment.Sextet.Ready.coercive
#print axioms Erdos749.Moment.Sextet.square_six
#print axioms Erdos749.Moment.Sextet.profile_price
#print axioms Erdos749.Moment.Sextet.supply
#print axioms Erdos749.Moment.Sextet.growing
#print axioms Erdos749.Moment.Sextet.feasible
#print axioms Erdos749.Moment.Sextet.Proof.sound
#print axioms Erdos749.Moment.Sextet.growing_no_gap
#print axioms Erdos749.Moment.Sextet.no_gap

-- Wave 2: separated negative-square witnesses for the projective tile kernel.
#check Erdos749.Moment.Horizon.popular
#check Erdos749.Moment.Horizon.abundant
#check Erdos749.Moment.Horizon.orthogonal
#check Erdos749.Moment.Horizon.Upper.row_bound
#check Erdos749.Moment.Horizon.sample_poly
#check Erdos749.Moment.Horizon.sample_lt
#check Erdos749.Moment.Horizon.failure
#check Erdos749.Moment.Horizon.beyond
#check Erdos749.Moment.Horizon.eventually_negative
#check Erdos749.Moment.Horizon.thick
#print axioms Erdos749.Moment.Horizon.popular
#print axioms Erdos749.Moment.Horizon.abundant
#print axioms Erdos749.Moment.Horizon.orthogonal
#print axioms Erdos749.Moment.Horizon.Upper.row_bound
#print axioms Erdos749.Moment.Horizon.sample_poly
#print axioms Erdos749.Moment.Horizon.sample_lt
#print axioms Erdos749.Moment.Horizon.failure
#print axioms Erdos749.Moment.Horizon.beyond
#print axioms Erdos749.Moment.Horizon.eventually_negative
#print axioms Erdos749.Moment.Horizon.thick

-- Wave 2: sharp exponential positivity window for the cap-eight kernel.
#check Erdos749.Moment.Zenith.reveal
#check Erdos749.Moment.Zenith.reverse_double
#check Erdos749.Moment.Zenith.Capacity.series
#check Erdos749.Moment.Zenith.Capacity.twice
#check Erdos749.Moment.Zenith.Capacity.credit
#check Erdos749.Moment.Zenith.square_six
#check Erdos749.Moment.Zenith.supply
#check Erdos749.Moment.Zenith.growing
#check Erdos749.Moment.Zenith.growing_no_gap
#print axioms Erdos749.Moment.Zenith.reveal
#print axioms Erdos749.Moment.Zenith.reverse_double
#print axioms Erdos749.Moment.Zenith.Capacity.series
#print axioms Erdos749.Moment.Zenith.Capacity.twice
#print axioms Erdos749.Moment.Zenith.Capacity.credit
#print axioms Erdos749.Moment.Zenith.square_six
#print axioms Erdos749.Moment.Zenith.supply
#print axioms Erdos749.Moment.Zenith.growing
#print axioms Erdos749.Moment.Zenith.growing_no_gap

-- Wave 2: exact anchored proof hierarchy, private completions and all-order obstruction.
#check Erdos749.Moment.Apex.independent
#check Erdos749.Moment.Apex.oracle
#check Erdos749.Moment.Apex.ground
#check Erdos749.Moment.Apex.projective
#check Erdos749.Moment.Apex.supply
#check Erdos749.Moment.Apex.Ready.no_misses
#check Erdos749.Moment.Apex.Ready.all_prefixes
#check Erdos749.Moment.Apex.Ready.square
#check Erdos749.Moment.Apex.Ready.replay
#check Erdos749.Moment.Apex.Proof.sound
#check Erdos749.Moment.Apex.Proof.failed
#check Erdos749.Moment.Apex.no_proof
#check Erdos749.Moment.Apex.Proof.lower_bound
#check Erdos749.Moment.Apex.obstruction_iff
#check Erdos749.Moment.Apex.negation_iff
#print axioms Erdos749.Moment.Apex.independent
#print axioms Erdos749.Moment.Apex.oracle
#print axioms Erdos749.Moment.Apex.ground
#print axioms Erdos749.Moment.Apex.projective
#print axioms Erdos749.Moment.Apex.supply
#print axioms Erdos749.Moment.Apex.Ready.no_misses
#print axioms Erdos749.Moment.Apex.Ready.all_prefixes
#print axioms Erdos749.Moment.Apex.Ready.square
#print axioms Erdos749.Moment.Apex.Ready.replay
#print axioms Erdos749.Moment.Apex.Proof.sound
#print axioms Erdos749.Moment.Apex.Proof.failed
#print axioms Erdos749.Moment.Apex.no_proof
#print axioms Erdos749.Moment.Apex.Proof.lower_bound
#print axioms Erdos749.Moment.Apex.obstruction_iff
#print axioms Erdos749.Moment.Apex.negation_iff

-- Wave 2: projective rank repair of degree-six squares at cap eight, uniformly on all horizons.
#check Erdos749.Moment.Crown.Frame.add_rank
#check Erdos749.Moment.Crown.Reserve.coercive
#check Erdos749.Moment.Crown.projective
#check Erdos749.Moment.Crown.square_six
#check Erdos749.Moment.Crown.needed
#check Erdos749.Moment.Crown.patch_bound
#check Erdos749.Moment.Crown.Overlay.joint
#check Erdos749.Moment.Crown.Overlay.level
#check Erdos749.Moment.Crown.forever
#check Erdos749.Moment.Crown.supply
#check Erdos749.Moment.Crown.growing
#check Erdos749.Moment.Crown.feasible
#check Erdos749.Moment.Crown.growing_no_gap
#print axioms Erdos749.Moment.Crown.Frame.add_rank
#print axioms Erdos749.Moment.Crown.Reserve.coercive
#print axioms Erdos749.Moment.Crown.projective
#print axioms Erdos749.Moment.Crown.square_six
#print axioms Erdos749.Moment.Crown.needed
#print axioms Erdos749.Moment.Crown.patch_bound
#print axioms Erdos749.Moment.Crown.Overlay.joint
#print axioms Erdos749.Moment.Crown.Overlay.level
#print axioms Erdos749.Moment.Crown.forever
#print axioms Erdos749.Moment.Crown.supply
#print axioms Erdos749.Moment.Crown.growing
#print axioms Erdos749.Moment.Crown.feasible
#print axioms Erdos749.Moment.Crown.growing_no_gap

-- Wave 2: degree-five upper-cap localizers at every horizon.
#check Erdos749.Moment.Halo.Stable.same
#check Erdos749.Moment.Halo.Line.assemble
#check Erdos749.Moment.Halo.Stocked.coercive
#check Erdos749.Moment.Halo.Line.patch_bound
#check Erdos749.Moment.Halo.Uniform.global
#check Erdos749.Moment.Halo.Uniform.any
#check Erdos749.Moment.Halo.Uniform.upper
#check Erdos749.Moment.Halo.Level.rounded
#check Erdos749.Moment.Halo.Level.ordered_cap
#check Erdos749.Moment.Halo.growing
#check Erdos749.Moment.Halo.feasible
#check Erdos749.Moment.Halo.Proof.sound
#check Erdos749.Moment.Halo.growing_no_gap
#check Erdos749.Moment.Halo.no_gap
#print axioms Erdos749.Moment.Halo.Stable.same
#print axioms Erdos749.Moment.Halo.Line.assemble
#print axioms Erdos749.Moment.Halo.Stocked.coercive
#print axioms Erdos749.Moment.Halo.Line.patch_bound
#print axioms Erdos749.Moment.Halo.Uniform.global
#print axioms Erdos749.Moment.Halo.Uniform.any
#print axioms Erdos749.Moment.Halo.Uniform.upper
#print axioms Erdos749.Moment.Halo.Level.rounded
#print axioms Erdos749.Moment.Halo.Level.ordered_cap
#print axioms Erdos749.Moment.Halo.growing
#print axioms Erdos749.Moment.Halo.feasible
#print axioms Erdos749.Moment.Halo.Proof.sound
#print axioms Erdos749.Moment.Halo.growing_no_gap
#print axioms Erdos749.Moment.Halo.no_gap

-- Wave 2: full order-six positivity at arbitrary one- and two-bit assignments.
#check Erdos749.Moment.Clasp.chosen
#check Erdos749.Moment.Clasp.same
#check Erdos749.Moment.Clasp.Stage.coercive
#check Erdos749.Moment.Clasp.repaired
#check Erdos749.Moment.Clasp.budget
#check Erdos749.Moment.Clasp.pin_bound
#check Erdos749.Moment.Clasp.conditioned
#check Erdos749.Moment.Clasp.Level.strict_nonnegative
#check Erdos749.Moment.Clasp.Level.table
#check Erdos749.Moment.Clasp.growing
#check Erdos749.Moment.Clasp.feasible
#check Erdos749.Moment.Clasp.Proof.sound
#check Erdos749.Moment.Clasp.growing_no_gap
#check Erdos749.Moment.Clasp.no_gap
#print axioms Erdos749.Moment.Clasp.chosen
#print axioms Erdos749.Moment.Clasp.same
#print axioms Erdos749.Moment.Clasp.Stage.coercive
#print axioms Erdos749.Moment.Clasp.repaired
#print axioms Erdos749.Moment.Clasp.budget
#print axioms Erdos749.Moment.Clasp.pin_bound
#print axioms Erdos749.Moment.Clasp.conditioned
#print axioms Erdos749.Moment.Clasp.Level.strict_nonnegative
#print axioms Erdos749.Moment.Clasp.Level.table
#print axioms Erdos749.Moment.Clasp.growing
#print axioms Erdos749.Moment.Clasp.feasible
#print axioms Erdos749.Moment.Clasp.Proof.sound
#print axioms Erdos749.Moment.Clasp.growing_no_gap
#print axioms Erdos749.Moment.Clasp.no_gap

-- Wave 2: full order-six coverage and cap matrices, with a simultaneous tail dual.
#check Erdos749.Moment.Vela.Band.third
#check Erdos749.Moment.Vela.Trace.Band_psd
#check Erdos749.Moment.Vela.ideal_psd
#check Erdos749.Moment.Vela.noise
#check Erdos749.Moment.Vela.near
#check Erdos749.Moment.Vela.far
#check Erdos749.Moment.Vela.guide_psd
#check Erdos749.Moment.Vela.raw_error
#check Erdos749.Moment.Vela.lower_raw
#check Erdos749.Moment.Vela.band_cover
#check Erdos749.Moment.Vela.Level.hit5
#check Erdos749.Moment.Vela.Level.ordered5
#check Erdos749.Moment.Vela.growing
#check Erdos749.Moment.Vela.feasible
#check Erdos749.Moment.Vela.Proof.sound
#check Erdos749.Moment.Vela.Proof.dual
#check Erdos749.Moment.Vela.simultaneous
#check Erdos749.Moment.Vela.Tail.sound
#check Erdos749.Moment.Vela.growing_no_tail
#check Erdos749.Moment.Vela.no_tail
#check Erdos749.Moment.Vela.growing_no_gap
#print axioms Erdos749.Moment.Vela.Band.third
#print axioms Erdos749.Moment.Vela.Trace.Band_psd
#print axioms Erdos749.Moment.Vela.ideal_psd
#print axioms Erdos749.Moment.Vela.noise
#print axioms Erdos749.Moment.Vela.near
#print axioms Erdos749.Moment.Vela.far
#print axioms Erdos749.Moment.Vela.guide_psd
#print axioms Erdos749.Moment.Vela.raw_error
#print axioms Erdos749.Moment.Vela.lower_raw
#print axioms Erdos749.Moment.Vela.band_cover
#print axioms Erdos749.Moment.Vela.Level.hit5
#print axioms Erdos749.Moment.Vela.Level.ordered5
#print axioms Erdos749.Moment.Vela.growing
#print axioms Erdos749.Moment.Vela.feasible
#print axioms Erdos749.Moment.Vela.Proof.sound
#print axioms Erdos749.Moment.Vela.Proof.dual
#print axioms Erdos749.Moment.Vela.simultaneous
#print axioms Erdos749.Moment.Vela.Tail.sound
#print axioms Erdos749.Moment.Vela.growing_no_tail
#print axioms Erdos749.Moment.Vela.no_tail
#print axioms Erdos749.Moment.Vela.growing_no_gap

-- Wave 2: one half-dimensional polynomial graph with both flat and pair caps.
#check Erdos749.Trellis.flat
#check Erdos749.Trellis.self
#check Erdos749.Trellis.incidence
#check Erdos749.Trellis.point_cap
#check Erdos749.Trellis.graph_card
#check Erdos749.Trellis.graph_flat
#check Erdos749.Trellis.graph_sum
#print axioms Erdos749.Trellis.flat
#print axioms Erdos749.Trellis.self
#print axioms Erdos749.Trellis.incidence
#print axioms Erdos749.Trellis.point_cap
#print axioms Erdos749.Trellis.graph_card
#print axioms Erdos749.Trellis.graph_flat
#print axioms Erdos749.Trellis.graph_sum

-- Wave 2: simultaneous large and small arbitrary lists with independent last rows.
#check Erdos749.Trellis.price_fibre
#check Erdos749.Trellis.spread
#check Erdos749.Trellis.independent
#check Erdos749.Trellis.Light.tail
#check Erdos749.Trellis.rows_light
#check Erdos749.Trellis.Loom.card
#check Erdos749.Trellis.Loom.cap
#check Erdos749.Trellis.prepare
#check Erdos749.Trellis.selector
#print axioms Erdos749.Trellis.price_fibre
#print axioms Erdos749.Trellis.spread
#print axioms Erdos749.Trellis.independent
#print axioms Erdos749.Trellis.Light.tail
#print axioms Erdos749.Trellis.rows_light
#print axioms Erdos749.Trellis.Loom.card
#print axioms Erdos749.Trellis.Loom.cap
#print axioms Erdos749.Trellis.prepare
#print axioms Erdos749.Trellis.selector

-- Wave 2: one square-root companion with simultaneous two-tier caps.
#check Erdos749.Trellis.Gate.safe
#check Erdos749.Trellis.together
#check Erdos749.Trellis.simultaneous
#check Erdos749.Trellis.companion
#print axioms Erdos749.Trellis.Gate.safe
#print axioms Erdos749.Trellis.together
#print axioms Erdos749.Trellis.simultaneous
#print axioms Erdos749.Trellis.companion

-- Wave 2: cyclic word version at every width, with uniform constants.
#check Erdos749.Trellis.Light.cover
#check Erdos749.Trellis.Codec.cover
#check Erdos749.Trellis.Codec.light
#check Erdos749.Trellis.coded
#check Erdos749.Trellis.words
#check Erdos749.Trellis.supply
#print axioms Erdos749.Trellis.Light.cover
#print axioms Erdos749.Trellis.Codec.cover
#print axioms Erdos749.Trellis.Codec.light
#print axioms Erdos749.Trellis.coded
#print axioms Erdos749.Trellis.words
#print axioms Erdos749.Trellis.supply

-- Wave 2: deterministic shell lift, coverage and the one-strip scale.
#check Erdos749.Harbor.coverage
#check Erdos749.Harbor.density
#check Erdos749.Harbor.full_density
#check Erdos749.Harbor.thin
#check Erdos749.Harbor.charge_bound
#check Erdos749.Harbor.charge_log
#check Erdos749.Harbor.charge_refined
#check Erdos749.Harbor.tile_light
#check Erdos749.Harbor.serial
#check Erdos749.Harbor.buy
#check Erdos749.Harbor.stages
#check Erdos749.Harbor.full
#check Erdos749.Harbor.fixed
#print axioms Erdos749.Harbor.coverage
#print axioms Erdos749.Harbor.density
#print axioms Erdos749.Harbor.full_density
#print axioms Erdos749.Harbor.thin
#print axioms Erdos749.Harbor.charge_bound
#print axioms Erdos749.Harbor.charge_log
#print axioms Erdos749.Harbor.charge_refined
#print axioms Erdos749.Harbor.tile_light
#print axioms Erdos749.Harbor.serial
#print axioms Erdos749.Harbor.buy
#print axioms Erdos749.Harbor.stages
#print axioms Erdos749.Harbor.full
#print axioms Erdos749.Harbor.fixed

-- Wave 2: two moving strips, simultaneous near tests and deterministic far forecasts.
#check Erdos749.Splice.Lane.deck_bound
#check Erdos749.Splice.Lane.aimed
#check Erdos749.Splice.layer_law
#check Erdos749.Splice.routine
#check Erdos749.Splice.pin_bound
#check Erdos749.Splice.mass
#check Erdos749.Splice.stress_bound
#print axioms Erdos749.Splice.Lane.deck_bound
#print axioms Erdos749.Splice.Lane.aimed
#print axioms Erdos749.Splice.layer_law
#print axioms Erdos749.Splice.routine
#print axioms Erdos749.Splice.pin_bound
#print axioms Erdos749.Splice.mass
#print axioms Erdos749.Splice.stress_bound
#check Erdos749.Foresight.sequence
#print axioms Erdos749.Foresight.sequence
#check Erdos749.Timber.Mature.inside_budget
#check Erdos749.Timber.Mature.old_tilt
#check Erdos749.Timber.weighted_choice
#check Erdos749.Timber.clash_near
#check Erdos749.Timber.clash_rate
#check Erdos749.Timber.overlap
#check Erdos749.Timber.fabric_opp
#check Erdos749.Timber.count_lower
#check Erdos749.Timber.flock_mass
#print axioms Erdos749.Timber.Mature.inside_budget
#print axioms Erdos749.Timber.Mature.old_tilt
#print axioms Erdos749.Timber.weighted_choice
#print axioms Erdos749.Timber.clash_near
#print axioms Erdos749.Timber.clash_rate
#print axioms Erdos749.Timber.overlap
#print axioms Erdos749.Timber.fabric_opp
#print axioms Erdos749.Timber.count_lower
#print axioms Erdos749.Timber.flock_mass
#check Erdos749.Jetty.rate_light
#check Erdos749.Jetty.far_count
#check Erdos749.Jetty.pool_size
#check Erdos749.Jetty.single_size
#check Erdos749.Jetty.volume_light
#check Erdos749.Jetty.forward
#check Erdos749.Jetty.near_count
#check Erdos749.Jetty.launch
#check Erdos749.Jetty.Ready.improve
#check Erdos749.Jetty.journey
#check Erdos749.Jetty.full
#check Erdos749.Jetty.fixed
#print axioms Erdos749.Jetty.rate_light
#print axioms Erdos749.Jetty.far_count
#print axioms Erdos749.Jetty.pool_size
#print axioms Erdos749.Jetty.single_size
#print axioms Erdos749.Jetty.volume_light
#print axioms Erdos749.Jetty.forward
#print axioms Erdos749.Jetty.near_count
#print axioms Erdos749.Jetty.launch
#print axioms Erdos749.Jetty.Ready.improve
#print axioms Erdos749.Jetty.journey
#print axioms Erdos749.Jetty.full
#print axioms Erdos749.Jetty.fixed

-- Wave 2: exact cyclic bases from separated subalphabets and two-strip splicing.
#check Erdos749.Dial.Layout.separate
#check Erdos749.Dial.Layout.entire
#check Erdos749.Dial.painting
#check Erdos749.Dial.Layout.mask
#check Erdos749.Dial.Layout.pick
#check Erdos749.Dial.Layout.aim
#check Erdos749.Dial.Layout.bound_one
#check Erdos749.Dial.album
#print axioms Erdos749.Dial.Layout.separate
#print axioms Erdos749.Dial.Layout.entire
#print axioms Erdos749.Dial.painting
#print axioms Erdos749.Dial.Layout.mask
#print axioms Erdos749.Dial.Layout.pick
#print axioms Erdos749.Dial.Layout.aim
#print axioms Erdos749.Dial.Layout.bound_one
#print axioms Erdos749.Dial.album
#check Erdos749.Page.copies_le
#check Erdos749.Page.sheet_cap
#check Erdos749.Page.basis
#check Erdos749.Page.flex_sum
#check Erdos749.Page.dressed
#print axioms Erdos749.Page.copies_le
#print axioms Erdos749.Page.sheet_cap
#print axioms Erdos749.Page.basis
#print axioms Erdos749.Page.flex_sum
#print axioms Erdos749.Page.dressed

-- Wave 2: a complete front selector with simultaneous exponential moments.
#check Erdos749.Trident.cones_full
#check Erdos749.Trident.cones_cap
#check Erdos749.Trident.cones_line
#check Erdos749.Trident.lines_safe
#check Erdos749.Trident.spread
#check Erdos749.Trident.prepare
#check Erdos749.Trident.Bridge.complete
#check Erdos749.Trident.house_bridge
#check Erdos749.Trident.words
#check Erdos749.Trident.size
#check Erdos749.Trident.supply
#check Erdos749.Trident.flexible
#print axioms Erdos749.Trident.cones_full
#print axioms Erdos749.Trident.cones_cap
#print axioms Erdos749.Trident.cones_line
#print axioms Erdos749.Trident.lines_safe
#print axioms Erdos749.Trident.spread
#print axioms Erdos749.Trident.prepare
#print axioms Erdos749.Trident.Bridge.complete
#print axioms Erdos749.Trident.house_bridge
#print axioms Erdos749.Trident.words
#print axioms Erdos749.Trident.size
#print axioms Erdos749.Trident.supply
#print axioms Erdos749.Trident.flexible

-- Wave 2: complete basis and zero-hole anchored tables with a two-strip representation bound.
#check Erdos749.Keel.store_complete
#check Erdos749.Keel.rate_light
#check Erdos749.Keel.lake_size
#check Erdos749.Keel.far_count
#check Erdos749.Keel.outer_good
#check Erdos749.Keel.pool_size
#check Erdos749.Keel.narrow_count
#check Erdos749.Keel.single_size
#check Erdos749.Keel.volume_light
#check Erdos749.Keel.buy
#check Erdos749.Keel.forward
#check Erdos749.Keel.near_count
#check Erdos749.Keel.assemble
#check Erdos749.Keel.journey
#check Erdos749.Keel.basis
#check Erdos749.Keel.complete
#check Erdos749.Keel.prefixes
#check Erdos749.Keel.table
#print axioms Erdos749.Keel.store_complete
#print axioms Erdos749.Keel.rate_light
#print axioms Erdos749.Keel.lake_size
#print axioms Erdos749.Keel.far_count
#print axioms Erdos749.Keel.outer_good
#print axioms Erdos749.Keel.pool_size
#print axioms Erdos749.Keel.narrow_count
#print axioms Erdos749.Keel.single_size
#print axioms Erdos749.Keel.volume_light
#print axioms Erdos749.Keel.buy
#print axioms Erdos749.Keel.forward
#print axioms Erdos749.Keel.near_count
#print axioms Erdos749.Keel.assemble
#print axioms Erdos749.Keel.journey
#print axioms Erdos749.Keel.basis
#print axioms Erdos749.Keel.complete
#print axioms Erdos749.Keel.prefixes
#print axioms Erdos749.Keel.table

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
