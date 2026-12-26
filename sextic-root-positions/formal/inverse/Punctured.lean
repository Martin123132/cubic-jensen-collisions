import NonEven
import RecordBound
import ThreeDiscLaw

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- No reflection of either argument is needed on this ball. -/
theorem non_even_timing {x : Source} (hn : NonEven x) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      dist y z ≤ K * timing y z :=
  timing_from_rank (m := 12+1) (by decide)
    (non_even_rank hn (m := 12) (by decide) (.inl le_rfl))

theorem reflected_cost (x : Source) : timing x (mirror x) = 0 := by
  refine le_antisymm ?_ (optimal_time _ _).1
  rw [timing,mirror_sample,bottleneck]
  exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨le_rfl,Matched.self le_rfl _⟩

/-- Exact domain of the two-input timing estimate without taking a quotient. -/
theorem unreflected_iff (x : Source) :
    (∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      dist y z ≤ K * timing y z) ↔ NonEven x := by
  refine ⟨?_,fun hn => non_even_timing hn⟩
  rintro ⟨δ,K,hδ,_,h⟩
  rcases x with ⟨a,b,c,d⟩
  by_contra he
  change ¬(a ≠ 0 ∨ c ≠ 0) at he
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  let w : ℂ := ↑(δ/2)
  have wn : w ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'
  have hw : ‖w‖ < δ := by
    rw [show w = (↑(δ/2) : ℂ) from rfl, Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    linarith
  let y : Source := (w,b,0,d)
  have hy : y ∈ Metric.ball (base b d) δ := by
    simp [Metric.mem_ball,Prod.dist_eq,y,base,hw]
  have le := h y hy (mirror y) (Frame.ball_act true hy)
  rw [reflected_cost,mul_zero] at le
  have eq : w = -w := congrArg Prod.fst (dist_le_zero.mp le)
  apply wn
  linear_combination eq/2

end Rank

/-- Complete pointwise local inverse on the punctured heat slice. This statement
does not assert a common radius or constant over all nonzero base points. -/
theorem punctured_timing (x : Source) (hx : x ≠ 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        quotientDist y z ≤ K * timing y z := by
  by_cases hn : Rank.NonEven x
  · obtain ⟨δ,K,hδ,hK,le⟩ := Rank.non_even_timing hn
    exact ⟨δ,K,hδ,hK,fun y hy z hz => (min_le_left _ _).trans (le y hy z hz)⟩
  rcases x with ⟨a,b,c,d⟩
  change ¬(a ≠ 0 ∨ c ≠ 0) at hn
  push Not at hn
  obtain ⟨rfl,rfl⟩ := hn
  have h : b ≠ 0 ∨ d ≠ 0 := by
    by_contra he
    push Not at he
    obtain ⟨rfl,rfl⟩ := he
    exact hx rfl
  exact even_timing_bound h

end Timing
