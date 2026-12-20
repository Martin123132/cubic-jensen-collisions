import PackBoundary

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

def W (B D : F[X]) (t m : F) :=
  6*L t m*B*D.derivative - 3*C t*L t m*B*D -
    15*L t m*B.derivative*D - 5*(L t m).derivative*B*D

private def U (A B : F[X]) (t : F) :=
  B*A.derivative.derivative + (B.derivative+C t*B)*A.derivative

private def E (A B D : F[X]) (t m : F) :=
  5*A.derivative*D + A*D.derivative + 2*C t*A*D - L t m*B^2

private theorem u_identity (A B : F[X]) (t m a : F) (ha : A.eval a = 0) :
    (ode (A^2*B) t m).eval a = 6*A.derivative.eval a*(U A B t).eval a := by
  simp only [ode,U,pow_two,derivative_mul,map_add,eval_mul,eval_add,eval_sub,eval_C,eval_X,
    eval_ofNat,ha,zero_mul,mul_zero,add_zero,zero_add]
  ring

-- E is identically zero before differentiation. Neither D nor L is cancelled.
private theorem w_identity (A B D : F[X]) (t m a : F) (ha : A.eval a = 0) :
    A.derivative.eval a * (W B D t m).eval a =
    (L t m*(B*(E A B D t m).derivative - 5*D*U A B t - 2*B.derivative*E A B D t m)
      - (L t m).derivative*B*E A B D t m).eval a := by
  simp only [W,U,E,pow_two,derivative_mul,map_add,map_sub,derivative_ofNat,derivative_C,
    eval_mul,eval_add,eval_sub,eval_C,eval_ofNat,ha,zero_mul,mul_zero,add_zero,zero_add]
  ring

theorem second_count {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n)
    (P : F[X]) (t m : F) (ho : ode P t m = 0)
    (s : Finset F) (B D : F[X]) (hp : P = lin s ^ 2 * B)
    (he : 5*(lin s).derivative*D + lin s*D.derivative + 2*C t*lin s*D = L t m * B^2) :
    lin s ∣ W B D t m := by
  have hE : E (lin s) B D t m = 0 := sub_eq_zero.mpr he
  have h2 : (2:F) ≠ 0 := by simpa using hv.nz (k:=2) (by decide) (by omega)
  have h3 : (3:F) ≠ 0 := by simpa using hv.nz (k:=3) (by decide) (by omega)
  have h6 : (6:F) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  apply lin_dvd
  intro a ha
  have z := (lin_eval s a).mpr ha
  have d := lin_simple _ ha
  have hu := u_identity (lin s) B t m a z
  rw [← hp,ho,eval_zero] at hu
  have zu := (mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero h6 d)
  have hw := w_identity (lin s) B D t m a z
  rw [hE,map_zero] at hw
  simp only [eval_mul,eval_sub,eval_zero,zu,mul_zero,sub_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left d

end Packing
