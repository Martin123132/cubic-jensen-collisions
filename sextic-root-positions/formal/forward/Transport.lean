import Approximate
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem expansion_add (s t : ℂ) (k : ℕ) :
    multiplier (s+t) k =
      ∑ i ∈ Finset.range (k+1), multiplier s i * multiplier t (k-i) := by
  unfold multiplier
  rw [add_div,add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have pos (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [pos]

theorem convolution (n : ℕ) (s t : ℂ) (P : ℂ[X]) (hp : P.natDegree ≤ n) :
    series n s (series n t P) = series n (s+t) P := by
  let F := fun i j : ℕ => C (multiplier s i * multiplier t j) * derivative^[2*(i+j)] P
  have rhs : series n (s+t) P =
      ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+1), F i (k-i) := by
    unfold series
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expansion_add,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [F,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [rhs,Finset.sum_range_diag_flip]
  unfold series
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_sum,Finset.mul_sum]
  have crop : ∑ j ∈ Finset.range (n+1-i), F i j = ∑ j ∈ Finset.range (n+1), F i j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) ?_
    intro j _ hj
    rw [Finset.mem_range] at hj
    unfold F
    rw [iterate_derivative_eq_zero (by omega),mul_zero]
  rw [crop]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F,iterate_derivative_C_mul,map_mul,mul_assoc,Nat.mul_add,Function.iterate_add_apply]

theorem heat_add (s t : ℂ) {P : ℂ[X]} (hp : 0 < P.natDegree) :
    heat s (heat t P) = heat (s+t) P := by
  rw [heat,degree_heat t hp,heat,heat]
  exact convolution _ _ _ _ le_rfl

theorem heat_monic {P : ℂ[X]} (hp : 0 < P.natDegree) (mon : P.Monic) (t : ℂ) :
    (heat t P).Monic := by
  unfold heat series
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero,Function.iterate_zero_apply,show multiplier t 0 = 1 by simp [multiplier],
    C_1,one_mul,add_comm _ P]
  unfold Monic
  rw [leadingCoeff_add_of_degree_lt']
  · exact mon
  refine degree_lt_degree (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _
    (n := P.natDegree - 1) ?_) (by omega))
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (by omega))

/-- The same degree-only bound at every trial time. -/
theorem trial_time (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℂ[X]) (t a : ℂ), P.Monic → P.natDegree = n →
      ∃ u : ℂ, Collision P u ∧
        dist u t ≤ C * max (‖(heat t P).eval a‖ ^ ((2:ℝ)/n))
          (‖(heat t P).derivative.eval a‖ ^ ((2:ℝ)/(n-1:ℕ))) := by
  obtain ⟨C,hc,h⟩ := approximate_double_root n hn
  refine ⟨C,hc,?_⟩
  intro P t a mon hp
  have pos : 0 < P.natDegree := by omega
  obtain ⟨s,hc,le⟩ := h (heat t P) a (heat_monic pos mon t) ((degree_heat t pos).trans hp)
  refine ⟨s+t,?_,by simpa only [dist_eq_norm,add_sub_cancel_right] using le⟩
  unfold Collision at hc ⊢
  rw [heat_add s t pos] at hc
  exact hc

end Nearby
