import ClockMap
import HermTime
import PowerSeriesID

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- The time polynomial is the actual power family, not a pullback-defined event set. -/
theorem power_census (m : ℕ) (l : ℝ) (hm : 0 < m) (hl : l ≠ 0) :
    {t : ℝ | t ≠ 0 ∧ (power m l t).discr = 0}.Finite ∧
    {t : ℝ | 0 < t ∧ (power m l t).discr = 0}.ncard = m/3 ∧
    {t : ℝ | t < 0 ∧ (power m l t).discr = 0}.ncard = m/2 - m/3 - delta m := by
  obtain ⟨hf,_,hn,_,hp⟩ := heat_census m
  have hi := (time_bij m l hm hl).1.injective
  have z : time m l 0 = 0 := by simp [time]
  have hne : ∀ q, time m l q ≠ 0 ↔ q ≠ 0 := by
    intro q
    conv_lhs => rhs; rw [← z]
    exact not_congr hi.eq_iff
  refine ⟨?_,?_,?_⟩
  · rw [time_image hm hl (U := fun q => q ≠ 0) (V := fun q => q ≠ 0)
      (fun _ h => h) hne]
    exact (hf.subset (fun _ h => h.2)).image _
  · rw [time_image hm hl (U := fun q => q < 0) (V := fun q => 0 < q)
      (fun _ h => h.ne) (time_pos hm hl), Set.ncard_image_of_injective _ hi]
    exact hn
  · rw [time_image hm hl (U := fun q => 0 < q) (V := fun q => q < 0)
      (fun _ h => h.ne') (time_neg hm hl), Set.ncard_image_of_injective _ hi]
    exact hp

#check power_census

#print axioms power_census
end CubicAppell.Census
