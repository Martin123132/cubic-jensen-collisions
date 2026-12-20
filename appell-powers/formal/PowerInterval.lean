import PowerBoth

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

theorem actual_interval {T : ℝ → ℝ} {q : ℝ} {I O : ℝ → Prop}
    (ha : StrictAnti T) (hs : Function.Surjective T) (ht : T q ≠ 0)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, I (T (q+h)) ∧ O (T (q-h))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ |T q| ∧
      (∀ u : ℝ, T q-η < u → u < T q → I u) ∧
      (∀ u : ℝ, T q < u → u < T q+η → O u) := by
  obtain ⟨δ,hd,hw⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have hh (h : ℝ) (h1 : 0 < h) (h2 : h < δ) : I (T (q+h)) ∧ O (T (q-h)) :=
    hw ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq,abs_of_pos h1] using h2),h1⟩
  let η := min |T q| (min (T q - T (q+δ)) (T (q-δ) - T q))
  have hη : 0 < η := lt_min (abs_pos.mpr ht) (lt_min
    (sub_pos.mpr (ha (lt_add_of_pos_right _ hd))) (sub_pos.mpr (ha (sub_lt_self _ hd))))
  have hbefore : η ≤ T q - T (q+δ) := (min_le_right _ _).trans (min_le_left _ _)
  have hafter : η ≤ T (q-δ) - T q := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,min_le_left _ _,?_,?_⟩
  · intro u hu hv
    obtain ⟨s,rfl⟩ := hs u
    have h1 : q < s := ha.lt_iff_gt.mp hv
    have h2 : s < q+δ := ha.lt_iff_gt.mp (show T (q+δ) < T s by linarith)
    simpa using (hh (s-q) (by linarith) (by linarith)).1
  · intro u hu hv
    obtain ⟨s,rfl⟩ := hs u
    have h1 : s < q := ha.lt_iff_gt.mp hu
    have h2 : q-δ < s := ha.lt_iff_gt.mp (show T s < T (q-δ) by linarith)
    simpa using (hh (q-s) (by linarith) (by linarith)).2

#print axioms actual_interval
end CubicAppell.Transfer
