import Complete
import Defect

-- Rigidity
#print axioms WildTrace.proj_eq
#print axioms WildTrace.trace_congr
#print axioms WildTrace.polar
#print axioms WildTrace.cubic_iff_triple
#print axioms WildTrace.descend
#print axioms WildTrace.cubic_iff_twist

-- Powers
#print axioms WildTrace.Model.repr_pow
#print axioms WildTrace.Model.high
#print axioms WildTrace.Model.trace_one
#print axioms WildTrace.Model.trace_pow
#print axioms WildTrace.Model.trace_vanish
#print axioms WildTrace.eval_trinomial
#print axioms WildTrace.lower_degree

-- Layer
#print axioms WildTrace.Model.kill_scalar
#print axioms WildTrace.Model.kill_p
#print axioms WildTrace.Model.p_dvd_pow
#print axioms WildTrace.Model.x_dvd_p
#print axioms WildTrace.Model.kill_xsq
#print axioms WildTrace.Model.split
#print axioms WildTrace.Model.x_nilpotent

-- Digit
#print axioms WildTrace.six_unit
#print axioms WildTrace.Digit.dim
#print axioms WildTrace.Digit.dvd
#print axioms WildTrace.Digit.hz
#print axioms WildTrace.Digit.last_zero
#print axioms WildTrace.Digit.last_eq
#print axioms WildTrace.Digit.unit_residue
#print axioms WildTrace.Digit.unit_of_residue
#print axioms WildTrace.Digit.tr_last
#print axioms WildTrace.Digit.last_cancel
#print axioms WildTrace.Digit.tr_nonzero
#print axioms WildTrace.Digit.cubic_nonzero

-- Slope
#print axioms WildTrace.left_pow
#print axioms WildTrace.fixed_layer
#print axioms WildTrace.Digit.weak_eqn
#print axioms WildTrace.Digit.split_reduced
#print axioms WildTrace.Digit.preserves_layer
#print axioms WildTrace.Digit.cube_necessary

-- Transfer
#print axioms WildTrace.Model.by_powers
#print axioms WildTrace.Model.move_pow
#print axioms WildTrace.Model.move_one
#print axioms WildTrace.Model.move_nat
#print axioms WildTrace.Model.move_scalar
#print axioms WildTrace.Model.mod_mul

-- Early
#print axioms WildTrace.invisible
#print axioms WildTrace.Digit.kill_high
#print axioms WildTrace.Digit.pure
#print axioms WildTrace.Digit.product
#print axioms WildTrace.Digit.cube_transfer
#print axioms WildTrace.Digit.first

-- Lift
#print axioms WildTrace.nil_of_factor
#print axioms WildTrace.near_unit
#print axioms WildTrace.lift_cube

-- Symmetry
#print axioms WildTrace.Digit.cube_dim
#print axioms WildTrace.Digit.trace_large
#print axioms WildTrace.Digit.cross
#print axioms WildTrace.Digit.weight_zero
#print axioms WildTrace.Digit.weight_step
#print axioms WildTrace.Digit.symmetry_basis
#print axioms WildTrace.Digit.symmetry

-- Middle
#print axioms WildTrace.Digit.weight_mod
#print axioms WildTrace.Digit.generator_nil
#print axioms WildTrace.Digit.weight_unit
#print axioms WildTrace.Digit.residue_dvd
#print axioms WildTrace.Digit.weight_ratio
#print axioms WildTrace.Digit.move_weight
#print axioms WildTrace.Digit.cube_sufficient
#print axioms WildTrace.Digit.middle

-- Orders
#print axioms WildTrace.at_zero
#print axioms WildTrace.at_self
#print axioms WildTrace.At.mul
#print axioms WildTrace.At.unit
#print axioms WildTrace.At.pow
#print axioms WildTrace.At.dvd
#print axioms WildTrace.At.nonzero
#print axioms WildTrace.At.lower
#print axioms WildTrace.At.eq_index
#print axioms WildTrace.at_exists
#print axioms WildTrace.binomial
#print axioms WildTrace.no_tie
#print axioms WildTrace.power_step
#print axioms WildTrace.power_orders

-- Obstruction
#print axioms WildTrace.gap_arith
#print axioms WildTrace.obstruction
#print axioms WildTrace.Digit.ramification
#print axioms WildTrace.Digit.root
#print axioms WildTrace.Digit.reduced_local
#print axioms WildTrace.Digit.reduced_live
#print axioms WildTrace.Digit.label_necessary

-- Matching
#print axioms WildTrace.deep_pow
#print axioms WildTrace.improve
#print axioms WildTrace.match_root

-- Isomorphism
#print axioms WildTrace.equivalent_of_iso
#print axioms WildTrace.eval_equiv
#print axioms WildTrace.Digit.common_ring
#print axioms WildTrace.Digit.final_digit

-- Precision
#print axioms WildTrace.precision
#print axioms WildTrace.vanishes_iff
#print axioms WildTrace.finite_law
#print axioms WildTrace.finite_vanishes_iff

-- Classes
#print axioms WildTrace.label_onto
#print axioms WildTrace.digit_label
#print axioms WildTrace.law
#print axioms WildTrace.quotient_size
#print axioms WildTrace.cube_class
#print axioms WildTrace.class_count
#print axioms WildTrace.sharp

-- Change
#print axioms WildTrace.trinomial_map
#print axioms WildTrace.change_basis
#print axioms WildTrace.change_smul
#print axioms WildTrace.change_in_basis
#print axioms WildTrace.change_repr
#print axioms WildTrace.change_inj
#print axioms WildTrace.change_surj
#print axioms WildTrace.change_trace
#print axioms WildTrace.change_kernel

-- Integers
#print axioms WildTrace.monic_tri
#print axioms WildTrace.eisenstein
#print axioms WildTrace.irreducible
#print axioms WildTrace.clear_denom
#print axioms WildTrace.integral_adjoin

-- Bridge
#print axioms WildTrace.integral_image
#print axioms WildTrace.field_bridge

-- FieldLaw
#print axioms WildTrace.graph_iff
#print axioms WildTrace.same_iff
#print axioms WildTrace.field_law
#print axioms WildTrace.field_vanishes
#print axioms WildTrace.pairwise
#print axioms WildTrace.degree49

-- Compact
#print axioms WildTrace.digit_eventually
#print axioms WildTrace.compact_subseq
#print axioms WildTrace.separate
#print axioms WildTrace.compact_root

-- Roots
#print axioms WildTrace.reduce_constant
#print axioms WildTrace.approximate
#print axioms WildTrace.root_label
#print axioms WildTrace.integral_root_iff

-- Fields
#print axioms WildTrace.integral_equation
#print axioms WildTrace.labels_of_fields
#print axioms WildTrace.fields_of_labels
#print axioms WildTrace.fields_iff
#print axioms WildTrace.detects_fields

-- Truncation
#print axioms WildTrace.unique_maximal
#print axioms WildTrace.point_zero
#print axioms WildTrace.point_eqn
#print axioms WildTrace.small_equation
#print axioms WildTrace.point_small
#print axioms WildTrace.small_map
#print axioms WildTrace.trunc_ext
#print axioms WildTrace.small_rings

-- Cutoff
#print axioms WildTrace.last_power
#print axioms WildTrace.last_local
#print axioms WildTrace.boundary_label
#print axioms WildTrace.factor_through
#print axioms WildTrace.long_rings
#print axioms WildTrace.ring_cutoff

-- Complete
#print axioms WildTrace.witness
#print axioms WildTrace.first_complete
#print axioms WildTrace.complete

-- Exponent
#print axioms WildTrace.Explicit.three_unit
#print axioms WildTrace.Explicit.criterion_index
#print axioms WildTrace.Explicit.index_spec
#print axioms WildTrace.Explicit.index_le
#print axioms WildTrace.Explicit.index_reduce
#print axioms WildTrace.Explicit.sufficient
#print axioms WildTrace.Explicit.exact_period
#print axioms WildTrace.Explicit.exact_index

-- Raise
#print axioms WildTrace.Explicit.jump
#print axioms WildTrace.Explicit.jump_exact
#print axioms WildTrace.Explicit.early_min
#print axioms WildTrace.Explicit.late_min
#print axioms WildTrace.Explicit.climb
#print axioms WildTrace.Explicit.climb_exact
#print axioms WildTrace.Explicit.power_bound
#print axioms WildTrace.Explicit.period

-- Ratio
#print axioms WildTrace.Explicit.tangent
#print axioms WildTrace.Explicit.first_layer

-- Periods
#print axioms WildTrace.Explicit.full_live
#print axioms WildTrace.Explicit.visible_live
#print axioms WildTrace.Explicit.periods

-- Transport
#print axioms WildTrace.Explicit.pairing_iff
#print axioms WildTrace.Explicit.weighted_test
#print axioms WildTrace.Explicit.preserves_iff

-- Tests
#print axioms WildTrace.Explicit.scale_val
#print axioms WildTrace.Explicit.test_map
#print axioms WildTrace.Explicit.test_of_bound
#print axioms WildTrace.Explicit.tests

-- IntegralWeights
#print axioms WildTrace.Explicit.weight_invertible
#print axioms WildTrace.Explicit.ratio_eq
#print axioms WildTrace.Explicit.reduce_theta
#print axioms WildTrace.Explicit.reduce_weight
#print axioms WildTrace.Explicit.reduce_scale
#print axioms WildTrace.Explicit.normal_image

-- Compatible
#print axioms WildTrace.Explicit.basis_reduction
#print axioms WildTrace.Explicit.transport_reduction
#print axioms WildTrace.Explicit.compatible
#print axioms WildTrace.Explicit.works_iff
#print axioms WildTrace.Explicit.image_point

-- Pointwise
#print axioms WildTrace.Explicit.Middle.pos
#print axioms WildTrace.Explicit.coeff_label
#print axioms WildTrace.Explicit.admissible_iff
#print axioms WildTrace.Explicit.coeff_admissible
#print axioms WildTrace.Explicit.strong_iff
#print axioms WildTrace.Explicit.pointwise
#print axioms WildTrace.Explicit.orders

-- Uniform
#print axioms WildTrace.Explicit.top_middle
#print axioms WildTrace.Explicit.uniform
#print axioms WildTrace.Explicit.single_multiplier
#print axioms WildTrace.Explicit.least_of_test
#print axioms WildTrace.Explicit.least_both
#print axioms WildTrace.Explicit.not_next
#print axioms WildTrace.Explicit.strict_saving

-- Closed
#print axioms WildTrace.Explicit.prime_power_mod
#print axioms WildTrace.Explicit.closed_index
#print axioms WildTrace.Explicit.even_power
#print axioms WildTrace.Explicit.trace_index
#print axioms WildTrace.Explicit.trace_mul

-- Defect
#print axioms WildTrace.Explicit.exact_error
#print axioms WildTrace.Explicit.exact_saving
