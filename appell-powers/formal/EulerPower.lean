import PowerPoly

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- A direct time polynomial, without any heat reparametrization. -/
def row (a b z : ℂ) (n : ℕ) : ℂ[X] :=
  (Q (C a * X) (C b * X) n).eval (C z)

theorem row_eval (a b z t : ℂ) (n : ℕ) :
    (row a b z n).eval t = (Q (a*t) (b*t) n).eval z := by
  unfold row
  have he := eval₂_at_apply (p := Q (C a * X) (C b * X) n) (evalRingHom t) (C z)
  have h := eval_map (p := Q (C a * X) (C b * X) n) (f := evalRingHom t) (x := z)
  rw [Q_map] at h
  rw [coe_evalRingHom,eval_C] at he
  simpa only [coe_evalRingHom,eval_mul,eval_C,eval_X] using he.symm.trans h.symm

theorem row_step (a b z : ℂ) (j : ℕ) :
    row a b z (j+3) = C z * row a b z (j+2) +
      C (2*a*(j+2)) * X * row a b z (j+1) +
      C (b*(j+2)*(j+1)) * X * row a b z j := by
  unfold row
  rw [Q.eq_4]
  simp only [eval_add,eval_mul,eval_X,eval_C,map_mul,map_add,map_one,map_ofNat,map_natCast,
    eval_one,eval_ofNat,eval_natCast]
  ring

theorem euler_row (a b z t : ℂ) (n : ℕ) :
    3*t*(row a b z n).derivative.eval t =
      (n:ℂ)*(Q (a*t) (b*t) n).eval z - z*(Q (a*t) (b*t) n).derivative.eval z +
        a*t*(Q (a*t) (b*t) n).derivative.derivative.eval z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => simp [row,Q]
    | 2 => simp [row,Q,pow_two,derivative_mul]; ring
    | j+3 =>
      rw [row_step,Q.eq_4]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,mul_one,eval_add,eval_mul,eval_X,eval_C,row_eval]
      have e := ih (j+2) (by omega)
      rw [Q_diff _ _ (j+1)] at e
      simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at e
      rw [Q_diff _ _ (j+1)]
      simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at e ⊢
      have u := ih (j+1) (by omega)
      simp only [Nat.cast_add,Nat.cast_one] at u
      linear_combination z*e + (2*a*(j+2)*t)*u + (b*(j+2)*(j+1)*t)*ih j (by omega)

#print axioms row_eval
#print axioms row_step
#print axioms euler_row
end CubicAppell.Transfer
