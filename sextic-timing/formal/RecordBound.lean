import Symmetric
import Project
noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem from_list_eq (m : ℕ) {u : Times} {x : Source}
    (e : entries u = (sample x).roots) : fromRoots m u = observe m x := by
  funext i
  rw [fromRoots,rebuild e]
  rfl

/-- On every bounded source set, even for repeated heat roots.
The argument uses one joint enumeration, not an ordering of the complex times. -/
theorem coefficient_upper (m : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Source, ‖x‖ ≤ B → ‖y‖ ≤ B →
      dist (observe m x) (observe m y) ≤ K * timing x y := by
  obtain ⟨R,hR⟩ := common_radius B
  obtain ⟨K,hK,h⟩ := list_lipschitz m R
  refine ⟨K,hK,?_⟩
  intro x y hx hy
  obtain ⟨u,v,hu,hv,huv⟩ := common_lists x y
  have k := h u v (hR x hx u hu) (hR y hy v hv)
  rw [from_list_eq m hu,from_list_eq m hv] at k
  exact k.trans (mul_le_mul_of_nonneg_left huv hK)

theorem lower_from_rank {m : ℕ} (hm : m ≤ 16) {x : Source}
    (h : Function.Injective (fderiv ℂ (observe m) x)) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        dist y z ≤ K * dist (observe m y) (observe m z) := by
  obtain ⟨K,hK,U,hU,hL⟩ := injective_lower (smooth_observe hm).contDiffAt h
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨δ,K,hδ,hK,fun y hy z hz => hL y (h hy) z (h hz)⟩

theorem timing_from_rank {m : ℕ} (hm : m ≤ 16) {x : Source}
    (h : Function.Injective (fderiv ℂ (observe m) x)) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      dist y z ≤ K * timing y z := by
  obtain ⟨δ,C,hδ,hC,hL⟩ := lower_from_rank hm h
  obtain ⟨K,hK,hU⟩ := coefficient_upper m (δ + ‖x‖)
  have near (y : Source) (hy : y ∈ Metric.ball x δ) : ‖y‖ ≤ δ + ‖x‖ := by
    rw [← dist_zero_right y,← dist_zero_right x]
    exact (dist_triangle y x 0).trans (add_le_add (Metric.mem_ball.mp hy).le le_rfl)
  refine ⟨δ,C*K,hδ,mul_nonneg hC hK,?_⟩
  intro y hy z hz
  apply (hL y hy z hz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hU _ _ (near _ hy) (near _ hz)) hC

end Rank
end Timing
