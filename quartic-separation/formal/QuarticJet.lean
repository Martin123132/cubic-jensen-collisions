import QuarticFamily

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

theorem iter_P (m k : ℕ) (q : ℂ) :
    (derivative^[k]) (P q m) = C (m.descFactorial k : ℂ) * P q (m-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,Nat.descFactorial_succ,
      Nat.cast_mul,map_mul,show m-(k+1) = m-k-1 by omega]
    cases m-k with
    | zero => simp [P]
    | succ t =>
      rw [appell,Nat.cast_succ,Nat.succ_sub_one]
      ring

/-- The finite exponential exp(r D^4) acting on the A8 polynomial. -/
theorem operator (m : ℕ) (q r : ℂ) :
    F m q r = P q m + ∑ j ∈ Finset.range (m/4),
      C (r^(j+1) / ((j+1).factorial : ℂ)) * (derivative^[4*(j+1)]) (P q m) := by
  simp only [F,U,at_quarter,RingHom.id_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iter_P,← mul_assoc,← map_mul,wt]
  congr 2
  ring

def slope (v a : ℂ) : ℂ := 4*a-64*v^2

theorem ode (q : ℂ) (m : ℕ) :
    (P q m).derivative.derivative.derivative =
    C (4*(m:ℂ))*P q m - C (4:ℂ)*X*(P q m).derivative - C (8*q)*(P q m).derivative.derivative := by
  apply Polynomial.funext
  intro x
  simp only [eval_sub,eval_mul,eval_C,eval_X]
  match m with
  | 0 => simp [P]
  | 1 => simp [P]
  | 2 => simp [P,pow_two,derivative_mul]; ring
  | j+3 =>
    simp only [appell,derivative_mul,derivative_C,zero_mul,zero_add]
    rw [P.eq_4 q j]
    simp only [eval_add,eval_mul,eval_X,eval_C,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

theorem jet_four (m : ℕ) (v a : ℂ) (h : (P v m).eval a = 0)
    (hd : (P v m).derivative.eval a = 0) :
    (derivative^[4] (P v m)).eval a =
      -slope v a * (P v m).derivative.derivative.eval a := by
  change (P v m).derivative.derivative.derivative.derivative.eval a = _
  rw [ode,derivative_sub,derivative_sub,derivative_C_mul,derivative_mul,
    derivative_C_mul,derivative_C_mul,ode]
  simp only [derivative_X,eval_one,eval_add,eval_sub,eval_mul,eval_X,eval_C,
    h,hd,slope]
  ring

theorem heat_partial (m : ℕ) (a v : ℂ) :
    HasDerivAt (fun q => (F m q 0).eval a) ((P v m).derivative.derivative.eval a) v := by
  simp only [at_zero]
  have h := ((Event.F m).eval (C a)).hasDerivAt v
  rw [Event.heat] at h
  simpa only [Event.spec_eval] using h

theorem quartic_partial (m : ℕ) (v a : ℂ) :
    HasDerivAt (fun r => (F m v r).eval a) ((derivative^[4] (P v m)).eval a) 0 := by
  let W : ℂ[X] := C ((P v m).eval a) + ∑ j ∈ Finset.range (m/4),
    X^(j+1) * C (((derivative^[4*(j+1)]) (P v m)).eval a / ((j+1).factorial : ℂ))
  have hw : (fun r => (F m v r).eval a) = fun r => W.eval r := by
    funext r
    simp only [operator,eval_add,eval_finsetSum,eval_mul,eval_C,W,eval_pow,eval_X]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : W.derivative.eval 0 = ((derivative^[4]) (P v m)).eval a := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp only [zero_add,W,coeff_add,coeff_C,one_ne_zero,ite_false,
      finsetSum_coeff,coeff_mul_C,coeff_X_pow]
    by_cases hm : 4 ≤ m
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i _ hi
        simp [hi]
    · have hd : (derivative^[4]) (P v m) = 0 :=
        iterate_derivative_eq_zero (by rw [(Event.shape_P _ _).2]; omega)
      simp [show m/4=0 by omega,hd]
  rw [hw,← he]
  exact W.hasDerivAt _

#print axioms operator
#print axioms jet_four
#print axioms quartic_partial

end CubicAppell.Quartic
