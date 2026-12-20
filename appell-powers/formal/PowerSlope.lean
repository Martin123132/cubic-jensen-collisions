import EulerPower

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

theorem row_power (m : ℕ) (l z t : ℂ) :
    (row (-1/(2*m)) (-l/m^2) z m).eval t = (power m l t).eval z := by
  rw [row_eval,power,show -1/(2*(m:ℂ))*t = -t/(2*m) by ring,
    show -l/(m:ℂ)^2*t = -t*l/m^2 by ring]

/-- A direct check of the coefficient, independent of the heat chart. -/
theorem power_pde {m : ℕ} (hm : 0 < m) (l z t : ℂ) :
    6*m*t * deriv (fun s : ℂ => (power m l s).eval z) t =
      2*m*((m:ℂ)*(power m l t).eval z - z*(power m l t).derivative.eval z) -
      t*(power m l t).derivative.derivative.eval z := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := euler_row (-1/(2*m)) (-l/m^2) z t m
  rw [show -1/(2*(m:ℂ))*t = -t/(2*m) by ring,
    show -l/(m:ℂ)^2*t = -t*l/m^2 by ring] at h
  have hf : (fun s : ℂ => (power m l s).eval z) =
      fun s => (row (-1/(2*m)) (-l/m^2) z m).eval s :=
    funext fun s => (row_power m l z s).symm
  rw [hf,((row (-1/(2*m)) (-l/m^2) z m).hasDerivAt t).deriv,power]
  rw [show 6*(m:ℂ)*t = 2*m*(3*t) by ring,mul_assoc,h,mul_add,
    ← mul_assoc _ (-t/(2*(m:ℂ))),mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn)]
  ring

theorem contact_slope {m : ℕ} (hm : 0 < m) {l z t : ℂ} (ht : t ≠ 0)
    (hz : (power m l t).eval z = 0) (hd : (power m l t).derivative.eval z = 0)
    (h2 : (power m l t).derivative.derivative.eval z ≠ 0) :
    -8 * deriv (fun s : ℂ => (power m l s).eval z) t /
      (power m l t).derivative.derivative.eval z = 4/(3*(m:ℂ)) := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := power_pde hm l z t
  rw [hz,hd,mul_zero,mul_zero,sub_zero,mul_zero,zero_sub] at h
  apply (div_eq_div_iff h2 (mul_ne_zero (by norm_num) hn)).mpr
  apply mul_left_cancel₀ ht
  linear_combination -4*h

#check power_pde
#check contact_slope

#print axioms row_power
#print axioms power_pde
#print axioms contact_slope
end CubicAppell.Transfer
