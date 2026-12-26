import SliceCosts

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- Conditions on the actual real polynomial, its six roots and its entire
    complex time list. The radius cap is uniform, not chosen after the pair. -/
structure Admissible (p : ℝ[X]) : Prop where
  centred_monic : Sext p
  fixed_b2 : p.coeff 4 = -15
  six_distinct : SixReal p
  radius : ∀ z ∈ (lift p).roots, ‖z‖ ≤ 5
  fifteen_times : (events (lift p)).card = 15
  simple_times : (events (lift p)).Nodup

theorem preserved {z : ℂ} (h : ℝ) :
    events ((Q z).scaleRoots (factor h:ℂ)) =
      (collisions z).map ((factor h:ℂ)^2 * ·) :=
  event_scale (centred z) (factor_ne h)

theorem admissible_of {h a : ℝ} {z : ℂ} (e : lift (source a) = (Q z).scaleRoots (factor h : ℂ))
    (six : SixReal (source a)) (rad : ∀ x ∈ (Q z).roots, ‖x‖ ≤ 5/6)
    (simple : (collisions z).Nodup) : Admissible (source a) := by
  refine ⟨source_sext a,b_two a,six,?_,?_,?_⟩
  · rw [e]; exact radius_five rad
  · rw [e,preserved,Multiset.card_map,card_times]
  rw [e,preserved]
  exact (Multiset.nodup_map_iff_of_injective
    (fun _ _ e => mul_left_cancel₀ (pow_ne_zero 2 (factor_ne h)) e)).mpr simple

theorem both :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Admissible (source h) ∧ Admissible (source (-h)) ∧
      ∀ t ∈ events (lift (source h)), t ∉ events (lift (source (-h))) := by
  obtain ⟨Y⟩ := build_charts
  have back := neg_near.comp approach
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)),
    approach.eventually unit_radius,back.eventually unit_radius,
    approach.eventually Y.exhaust,back.eventually Y.exhaust,
    approach.eventually Y.cross_free] with h hp hs b c s t x
  have pair := real_pair (show 0 < h from hp) hs
  refine ⟨admissible_of (lift_source h) pair.1 b s.2,
    admissible_of (lift_other h) pair.2 c t.2,?_⟩
  rw [lift_source,lift_other,preserved,preserved]
  intro v hv hw
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hv
  obtain ⟨b,hb,eq⟩ := Multiset.mem_map.mp hw
  have eb : b = a := mul_left_cancel₀ (pow_ne_zero 2 (factor_ne h)) eq
  exact x a ha (eb ▸ hb)

end Slice
