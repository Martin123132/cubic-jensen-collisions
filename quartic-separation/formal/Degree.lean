import Origin
import Mathlib.Algebra.Polynomial.Reverse

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def high (m : ℕ) (l : ℂ) :=
  discForm (C (-1/(2*(m:ℂ)))) (C (-l/(m:ℂ)^2) * X) m

theorem high_zero {m : ℕ} (hm : 0 < m) (l : ℂ) : (high m l).eval 0 ≠ 0 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [high,form_eval,eval_C,eval_mul,eval_X,mul_zero]
  exact herm_discr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hn)) _

theorem high_scale (m : ℕ) (l x : ℂ) (hx : x ≠ 0) :
    (high m l).eval x = x^(mass m) * (powerD m l).eval ((x^2)⁻¹) := by
  rw [high,form_eval,eval_C,eval_mul,eval_C,eval_X,powerD_eval,power,mass,
    ← disc_scale _ _ _ hx]
  congr 2 <;> simp only [div_eq_mul_inv] <;> field_simp

theorem reverse_value (p : ℂ[X]) (y : ℂ) (hy : y ≠ 0) :
    p.reverse.eval y = y^p.natDegree * p.eval y⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hy)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ p
  rw [invOf_eq_inv,inv_inv] at h
  change p.reverse.eval y * (y⁻¹)^p.natDegree = p.eval y⁻¹ at h
  rw [← h,← mul_assoc,mul_comm (y^_),mul_assoc,← mul_pow,mul_inv_cancel₀ hy,one_pow,mul_one]

theorem reciprocal (m : ℕ) (l : ℂ) :
    X^(mass m) * (powerD m l).reverse.comp (X^2) =
      X^(2*(powerD m l).natDegree) * high m l := by
  apply off_zero
  intro x hx
  rw [eval_mul,eval_comp,eval_mul,eval_pow,eval_pow,eval_pow,eval_X,
    reverse_value _ _ (pow_ne_zero 2 hx),high_scale _ _ _ hx,← pow_mul]
  ring

theorem twice_degree {m : ℕ} {l : ℂ} (hm : 0 < m) (hl : l ≠ 0) :
    2*(powerD m l).natDegree = mass m := by
  have hn : ((powerD m l).reverse.comp (X^2)).eval 0 ≠ 0 := by
    rw [eval_comp,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
      ← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr (powerD_ne hm hl)
  have h := exact_ord (reciprocal m l) (high_zero hm l)
  rw [exact_ord (k := mass m) rfl hn] at h
  exact h.symm

#print axioms high_scale
#print axioms reciprocal
#print axioms twice_degree
end CubicAppell.Census
