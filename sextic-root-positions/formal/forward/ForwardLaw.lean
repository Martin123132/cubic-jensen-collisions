import ActualTime
import PairChoice

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- The optimal time cost is achieved by a coupling with multiplicities,
even if several or all collision times coincide. -/
theorem full_coupling {n : ℕ} (hn : 2 ≤ n) {P Q : ℂ[X]}
    (p : P.Monic) (q : Q.Monic) (dp : P.natDegree = n) (dq : Q.natDegree = n) :
    0 ≤ bottleneck (times P) (times Q) ∧
    Matched (bottleneck (times P) (times Q)) (times P) (times Q) :=
  optimal ((time_card hn p dp).trans (time_card hn q dq).symm)

/-- R1 (4). No centring, coefficient bound, or simplicity assumption.
R can be any nonnegative common upper bound for the spatial moduli. -/
theorem forward_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℂ[X]) (R : ℝ), P.Monic → Q.Monic →
      P.natDegree = n → Q.natDegree = n → 0 ≤ R → Bounded P R → Bounded Q R →
      bottleneck (times P) (times Q) ≤
        C * R^((2:ℝ)-2/n) * (spatial P Q)^((2:ℝ)/n) := by
  obtain ⟨K,hk,h⟩ := tuple_bound_time hn
  refine ⟨K+1,by positivity,?_⟩
  intro P Q R p q dp dq hr bp bq
  obtain ⟨u,v,bu,bv,eu,ev,hcost⟩ := oriented hn hr p q dp dq bp bq
  rw [times,times,← actual p (by omega),← actual q (by omega),← eu,← ev]
  apply (h R u v hr bu bv).trans
  unfold exponent
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hr _)) (Real.rpow_le_rpow dist_nonneg hcost (by positivity))
    (by positivity) (by positivity)

/-- Same conclusion, stated directly on the matching relation. -/
theorem forward_matching (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℂ[X]) (R : ℝ), P.Monic → Q.Monic →
      P.natDegree = n → Q.natDegree = n → 0 ≤ R → Bounded P R → Bounded Q R →
      Matched (C * R^((2:ℝ)-2/n) * (spatial P Q)^((2:ℝ)/n)) (times P) (times Q) := by
  obtain ⟨C,hc,h⟩ := forward_bound n hn
  refine ⟨C,hc,?_⟩
  intro P Q R p q dp dq hr bp bq
  obtain ⟨W,a,b,e⟩ := (full_coupling hn p q dp dq).2
  exact ⟨W,a,b,fun z hz => (e z hz).trans (h P Q R p q dp dq hr bp bq)⟩

/-- The forward half of the sextic estimate in R1 (1). -/
theorem sextic_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℂ[X]) (R : ℝ), P.Monic → Q.Monic →
      P.natDegree = 6 → Q.natDegree = 6 → 0 ≤ R → Bounded P R → Bounded Q R →
      bottleneck (times P) (times Q) ^ 3 ≤ C * R^5 * spatial P Q := by
  obtain ⟨C,hc,h⟩ := forward_bound 6 (by decide)
  refine ⟨C^3,by positivity,?_⟩
  intro P Q R p q dp dq hr bp bq
  obtain ⟨u,v,_,_,_,_,e⟩ := oriented (by decide : 2 ≤ 6) hr p q dp dq bp bq
  have ds := (dist_nonneg (x := u) (y := v)).trans e
  have b := h P Q R p q dp dq hr bp bq
  refine (pow_le_pow_left₀ (full_coupling (by decide : 2 ≤ 6) p q dp dq).1 b 3).trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hr,← Real.rpow_mul_natCast ds]
  norm_num

end Forward
