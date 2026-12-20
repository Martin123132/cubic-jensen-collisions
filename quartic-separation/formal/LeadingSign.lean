import Degree

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Leading
open Polynomial Census Filter Topology
open scoped Classical

/-- Mathlib's factor relating the derivative resultant to the discriminant. -/
def normalizer (p : ℂ[X]) : ℂ :=
  (-1)^(p.natDegree*(p.natDegree-1)/2) * p.leadingCoeff

theorem normalizer_ne {p : ℂ[X]} (hp : p ≠ 0) : normalizer p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoeff_ne_zero.mpr hp)

theorem tri_shift (k : ℕ) :
    (3+k)*(3+k-1)/2 = k*(k-1)/2 + k*3 + 3 := by
  rw [← Nat.choose_two_right,← Nat.choose_two_right]
  rw [show 3+k = k+1+1+1 by omega]
  have e (j : ℕ) : (j+1).choose 2 = j + j.choose 2 := by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
  rw [e,e,e]
  omega

theorem cubic_sign {l g : ℂ[X]} (hg : g ≠ 0) (hm : l.Monic) (hl : l.natDegree = 3) :
    normalizer (l*g) = -(normalizer g * (-1)^(g.natDegree*3)) := by
  rw [normalizer,normalizer,natDegree_mul hm.ne_zero hg,hl,
      leadingCoeff_mul,hm.leadingCoeff,one_mul,tri_shift,pow_add,pow_add]
  ring

/-- The residual polynomial can have multiple roots. Only its degree must be positive. -/
theorem cubic_resultant {p g l : ℂ[X]} (hm : l.Monic) (hl : l.natDegree = 3)
    (he : p = l*g) (hdeg : 3 < p.natDegree) :
    resultant g p.derivative (p.natDegree-3) (p.natDegree-1) =
      -(normalizer p * g.discr * resultant l g 3 g.natDegree) := by
  have hg : g ≠ 0 := by
    intro hz
    simp [he,hz] at hdeg
  have d : p.natDegree = 3+g.natDegree := by
    rw [he,natDegree_mul hm.ne_zero hg,hl]
  have hpos : 0 < g.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hd : p.derivative = g.derivative*l + g*l.derivative := by
    rw [he,derivative_mul]
    ring
  have hmul := resultant_mul_right g g.derivative l g.natDegree le_rfl
  rw [natDegree_derivative,hl] at hmul
  have hh := resultant_comm g l g.natDegree 3
  rw [hd,show p.natDegree-3 = g.natDegree by omega,
      resultant_add_mul_right g _ l.derivative _ _ (by rw [natDegree_derivative,hl]; omega) le_rfl,
      show p.natDegree-1 = g.natDegree-1+3 by omega,hmul,resultant_deriv hpos,hh,he,
      cubic_sign hg hm hl]
  unfold normalizer
  ring

theorem signed_resultant {p g : ℂ[X]} {a : ℂ}
    (he : p = (X-C a)^3*g) (hdeg : 3 < p.natDegree) :
    resultant g p.derivative (p.natDegree-3) (p.natDegree-1) =
      -(normalizer p * g.discr * (g.eval a)^3) := by
  rw [cubic_resultant ((monic_X_sub_C _).pow 3) (by simp) he hdeg,
    resultant_X_sub_C_pow_left _ _ _ _ le_rfl]

/-- Identify the Taylor coefficient without assuming the limiting value is nonzero. -/
theorem coefficient_from_limit (p : ℂ[X]) (r L : ℂ) {k : ℕ} (h : k ≤ p.rootMultiplicity r)
    (hlim : Tendsto (fun s => p.eval (r+s)/s^k) (𝓝[≠] 0) (𝓝 L)) :
    (taylor r p).coeff k = L := by
  obtain ⟨g,he⟩ := dvd_trans (pow_dvd_pow (X-C r) h) (pow_rootMultiplicity_dvd p r)
  have hc : taylor r p = X^k * taylor r g := by
    rw [he,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  have ht : Tendsto (fun s => p.eval (r+s)/s^k) (𝓝[≠] 0) (𝓝 (g.eval r)) := by
    have hh : Tendsto (fun s : ℂ => r+s) (𝓝[≠] 0) (𝓝 r) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).const_add r)
    apply ((g.hasDerivAt r).continuousAt.tendsto.comp hh).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change g.eval (r+s) = p.eval (r+s)/s^k
    rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (show s ≠ 0 from hs))]
  rw [hc]
  simpa only [zero_add] using (coeff_X_pow_mul (taylor r g) k 0).trans
    ((taylor_coeff_zero r g).trans (tendsto_nhds_unique ht hlim))

#print axioms cubic_resultant
#print axioms signed_resultant
#print axioms coefficient_from_limit

end CubicAppell.Leading
