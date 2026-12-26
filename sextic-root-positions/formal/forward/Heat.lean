import Profile

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def multiplier (t : ℂ) (j : ℕ) : ℂ := (t / 2)^j / j.factorial

/-- Use a common cutoff across all monomials. Terms above half the
degree vanish, including for a translation of the input. -/
def series (n : ℕ) (t : ℂ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), C (multiplier t j) * derivative^[2*j] P

def heat (t : ℂ) (P : ℂ[X]) := series P.natDegree t P

theorem series_eval (n : ℕ) (t x : ℂ) (P : ℂ[X]) :
    (series n t P).eval x =
      ∑ j ∈ Finset.range (n+1), multiplier t j * (derivative^[2*j] P).eval x := by
  simp [series,eval_finsetSum]

theorem multiplier_step (t : ℂ) (j : ℕ) :
    multiplier t (j+1) * ((2*(j+1) : ℕ) : ℂ) = t * multiplier t j := by
  simp only [multiplier,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,pow_succ]
  have h : (j+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  field_simp

theorem series_smul (n : ℕ) (t a : ℂ) (P : ℂ[X]) :
    series n t (C a * P) = C a * series n t P := by
  simp only [series,iterate_derivative_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eval_mul_X {n : ℕ} (t x : ℂ) (P : ℂ[X]) (h : P.natDegree ≤ n) :
    (series n t (P*X)).eval x =
      x*(series n t P).eval x + t*(series n t P.derivative).eval x := by
  let A := fun j : ℕ => multiplier t j *
    (((2*j : ℕ) : ℂ) * (derivative^[2*j-1] P).eval x)
  have ha : ∑ j ∈ Finset.range (n+1), A j = t * (series n t P.derivative).eval x := by
    rw [Finset.sum_range_succ',series_eval,Finset.sum_range_succ]
    have z : derivative^[2*n] P.derivative = 0 := by
      rw [← Function.iterate_succ_apply]
      exact iterate_derivative_eq_zero (by omega)
    rw [z,eval_zero,mul_zero,add_zero,Finset.mul_sum]
    have a0 : A 0 = 0 := by simp [A]
    rw [a0,add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [A]
    rw [show 2*(j+1)-1=2*j+1 by omega,Function.iterate_succ_apply,← mul_assoc,
      multiplier_step,mul_assoc]
  rw [← ha,series_eval,series_eval,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [A,iterate_derivative_mul_X,eval_add,eval_mul,eval_X,nsmul_eq_mul,eval_natCast]
  ring

theorem series_one (n : ℕ) (t : ℂ) : series n t 1 = 1 := by
  unfold series
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [multiplier]
  intro i _ ni
  rw [iterate_derivative_eq_zero (by simp; omega),mul_zero]

theorem mono_eval {n : ℕ} (t x : ℂ) (i : ℕ) (hi : i ≤ n) :
    (series n t (X^i)).eval x = J i (t,x) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [series_one,J]
  | one =>
    rw [pow_one,← one_mul (X : ℂ[X]),eval_mul_X t x _ (by simp)]
    simp [series_one,J,show series n t 0 = 0 by simp [series]]
  | more i a b =>
    rw [pow_succ,eval_mul_X t x _ (by rw [natDegree_X_pow]; omega),
      b (by omega),derivative_X_pow, Nat.add_sub_cancel,
      series_smul,eval_mul,eval_C,a (by omega),J]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

end Nearby
