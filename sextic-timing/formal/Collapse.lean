import WeightedLaw

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem timing_zero_iff (x y : Source) :
    timing x y = 0 ↔ ∃ s, x = act s y := by
  constructor
  · intro h
    obtain ⟨K,_,b⟩ := bounded_slice (max ‖x‖ ‖y‖)
    obtain ⟨s,e⟩ := b x y (le_max_left ..) (le_max_right ..)
    rw [h,mul_zero] at e
    exact ⟨s,dist_le_zero.mp e⟩
  · rintro ⟨s,rfl⟩
    refine le_antisymm ?_ (optimal_time ..).1
    rw [timing,act_sample,bottleneck]
    exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨le_rfl,Matched.self le_rfl _⟩

theorem dilation_radius {r : ℝ} (hr : 0 < r) {x : Source} (hx : ‖x‖ = 1) :
    common (dilate r x) 0 = r := by
  have e := cancel_dilation hr.ne' x
  have le := (normal_le hr (dilate r x)).mp (by rw [e,hx])
  have lt : ¬radius (dilate r x) < r := by
    rw [← normal_lt hr,e,hx]
    exact lt_irrefl _
  exact le_antisymm (max_le le ((radius_le hr.le 0).mpr (by simp [hr.le])))
    ((not_lt.mp lt).trans (le_max_left ..))

/-- A single pair attains the four orders in (10) simultaneously:
each gap divided by the timing error is r^(j-2)/c, for either sign. -/
theorem sharp_collapse :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → ∃ x : Source,
      common x 0 = r ∧ timing x 0 = r^2 * c ∧ ∀ s : Bool,
      dist x.1 (act s 0).1 = r^3 ∧
      dist x.2.1 (act s 0).2.1 = r^4 ∧
      dist x.2.2.1 (act s 0).2.2.1 = r^5 ∧
      dist x.2.2.2 (act s 0).2.2.2 = r^6 := by
  let x : Source := (1,1,1,1)
  have hx : ‖x‖ = 1 := by simp [x,Prod.norm_def]
  have h : 0 < timing x 0 := by
    apply lt_of_le_of_ne (optimal_time ..).1
    intro e
    obtain ⟨s,hs⟩ := (timing_zero_iff ..).mp e.symm
    cases s <;> simp [x,act,mirror] at hs
  refine ⟨timing x 0,h,?_⟩
  intro r hr
  refine ⟨dilate r x,dilation_radius hr hx,?_,?_⟩
  · simpa only [dilate_zero] using timing_scaling hr x 0
  · intro s
    cases s <;> simp [x,dilate,act,mirror,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]

end Global
end Timing
