import HeatOrder

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem cubic_order {p : ℂ[X]} {c : ℂ} (hp : p ≠ 0) (hc : c ≠ 0) :
    (p.comp (C c*X^3)).rootMultiplicity 0 = 3*p.rootMultiplicity 0 := by
  obtain ⟨w,he,hw⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hn : w.eval 0 ≠ 0 := fun hz => hw (dvd_iff_isRoot.mpr hz)
  rw [map_zero,sub_zero] at he
  apply exact_ord (w := C c ^ p.rootMultiplicity 0 * w.comp (C c * X^3))
  · conv_lhs => rw [he,mul_comp,X_pow_comp,mul_pow,← pow_mul]
    ring
  · simpa [eval_comp] using mul_ne_zero (pow_ne_zero (p.rootMultiplicity 0) hc) hn

theorem right_order {m : ℕ} {d : ℂ} (hd : d ≠ 0) :
    ((C d*X)^mass m * heatD m).rootMultiplicity 0 = mass m + delta m := by
  obtain ⟨w,he,hw⟩ := heat_factorization m
  apply exact_ord (w := C d ^ mass m * w)
  · rw [he,mul_pow,pow_add]
    ring
  · rw [eval_mul,eval_pow,eval_C]
    exact mul_ne_zero (pow_ne_zero _ hd) hw

theorem origin_identity {m : ℕ} {l : ℂ} (hm : 0 < m) (hl : l ≠ 0) :
    3*(powerD m l).rootMultiplicity 0 = mass m + delta m := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : -128*l^2/m ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl)) hn
  have hd : 8*l/m ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hl) hn
  rw [← cubic_order (powerD_ne hm hl) hc,clock_poly hm hl,right_order hd]

theorem origin_order {m : ℕ} {l : ℂ} (hm : 0 < m) (hl : l ≠ 0) :
    (powerD m l).rootMultiplicity 0 = (m*(m-1)+2)/3 := by
  have h := origin_identity hm hl
  unfold mass delta at h
  split at h <;> omega

#print axioms origin_identity
#print axioms origin_order
end CubicAppell.Census
