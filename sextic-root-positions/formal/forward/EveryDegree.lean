import Prices

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 250000
set_option maxRecDepth 7000


variable {n : ℕ}


theorem active {u : Tuple n} (hn : 2 ≤ n) {t : ℂ} (ht : t ∈ times (src u)) :
    ∃ x, val u (t,x) = 0 ∧ slope u (t,x) = 0 := by
  unfold times at ht
  rw [← actual (src_monic u) (by rw [src_degree]; omega)] at ht
  change t ∈ (spec u).roots at ht
  have e : (spec u).IsRoot t := isRoot_of_mem_roots ht
  exact extract (by omega : 0 < n) (u := u) (t := t) e

theorem only_zero (hn : 2 ≤ n) {t : ℂ} (ht : t ∈ times (seed n 0 0)) : t = 0 := by
  have e : seed n 0 0 = src (0:Tuple n) := by rw [src_zero]; simp [seed]
  rw [e] at ht
  obtain ⟨x,u,v⟩ := active hn ht
  have hz : (t,x) = (0:Plane) := alone hn (z := (t,x)) u v
  exact congrArg Prod.fst hz

theorem zero_heat (P : ℂ[X]) : heat 0 P = P := by
  unfold heat series
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [multiplier]
  intro i _ ne
  simp [multiplier,zero_pow ne]

theorem ordinary (hn : 2 ≤ n) (y : ℂ) (r : (seed n 0 1).eval y = 0)
    (s : (seed n 0 1).derivative.eval y = 0) : False := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e : seed n 0 1 = X^n + 1 := by simp [seed]
  rw [e,derivative_add,derivative_one,add_zero,derivative_X_pow,eval_mul,
    eval_pow,eval_X,eval_C] at s
  have hy := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp s).resolve_left hn')
  rw [e,eval_add,eval_one,eval_pow,eval_X,hy,zero_pow (by omega),zero_add] at r
  exact one_ne_zero r

theorem all_apart (hn : 2 ≤ n) : Apart (times (seed n 0 0)) (times (seed n 0 1)) := by
  intro t ht hv
  rw [only_zero hn ht] at hv
  obtain ⟨m,d⟩ := seed_shape hn 0 1
  obtain ⟨u,hu⟩ := Timing.enumerate _ ((splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans d)
  rw [← recover m hu] at hv
  obtain ⟨y,r,s⟩ := active hn hv
  change (heat 0 (src u)).eval y = 0 at r
  change (heat 0 (src u)).derivative.eval y = 0 at s
  rw [zero_heat,recover m hu] at r s
  exact ordinary hn y r s

end Sharp
