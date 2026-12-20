import HeatOrder

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem power_simple {m : ℕ} (hm : 0 < m) {l t : ℝ} (hl : l ≠ 0) (ht : t ≠ 0)
    (he : (power m l t).discr = 0) :
    deriv (fun u : ℂ => (power m l u).discr) (t:ℂ) ≠ 0 := by
  have eq : (fun u : ℂ => (power m l u).discr) = fun u => (powerD m l).eval u :=
    funext fun u => (powerD_eval m l u).symm
  rw [eq,((powerD m l).hasDerivAt (t:ℂ)).deriv]
  obtain ⟨q,rfl⟩ := (time_bij m l hm hl).2 t
  have hq : q ≠ 0 := by intro h; simp [time,h] at ht
  have hz : (heatD m).eval (q:ℂ) = 0 :=
    (heatD_eval m _).trans ((tick_zero_iff hm hl hq).mp he)
  have hd := simple_D hz
  have hl' := Complex.ofReal_ne_zero.mpr hl
  have hq' := Complex.ofReal_ne_zero.mpr hq
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*(l:ℂ)/m ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hl') hn
  intro h
  rw [time_coe,tick] at h
  have e := congrArg (fun p : ℂ[X] => p.derivative.eval (q:ℂ)) (clock_poly hm hl')
  rw [derivative_mul,derivative_comp,eval_mul,eval_comp,eval_mul,eval_C,
    eval_pow,eval_X,h,mul_zero,eval_add,eval_mul,hz,mul_zero,zero_add,
    eval_mul,eval_pow,eval_mul,eval_C,eval_X] at e
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hb hq')) hd e.symm

#print axioms power_simple
end CubicAppell.Census
