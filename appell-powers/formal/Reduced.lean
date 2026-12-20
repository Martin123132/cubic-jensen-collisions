import Degree
import PowerSimple

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem reduced_census {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0) :
    ∃ R : ℂ[X], powerD m l = X^((m*(m-1)+2)/3) * R ∧ R.eval 0 ≠ 0 ∧
      R.natDegree = m*(m-1)/6 ∧
      (∀ t : ℝ, R.eval (t:ℂ) = 0 → R.derivative.eval (t:ℂ) ≠ 0) ∧
      {t : ℝ | 0 < t ∧ R.eval (t:ℂ) = 0}.ncard = m/3 ∧
      {t : ℝ | t < 0 ∧ R.eval (t:ℂ) = 0}.ncard = m/2 - m/3 - delta m := by
  have hl' := Complex.ofReal_ne_zero.mpr hl
  obtain ⟨R,hR,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (powerD_ne hm hl') 0
  have he : R.eval 0 ≠ 0 := fun hz => hn (dvd_iff_isRoot.mpr hz)
  have hne : R ≠ 0 := fun h => he (by rw [h,eval_zero])
  rw [map_zero,sub_zero,origin_order hm hl'] at hR
  refine ⟨R,hR,he,?_,?_,?_⟩
  · have h := twice_degree hm hl'
    rw [hR,natDegree_mul (pow_ne_zero _ X_ne_zero) hne,natDegree_X_pow,mass] at h
    omega
  · intro t ht hd
    have ht' : t ≠ 0 := by intro e; simp [e,he] at ht
    have hz : (power m l t).discr = 0 := by
      rw [← powerD_eval,hR,eval_mul,ht,mul_zero]
    have hs := power_simple hm hl ht' hz
    have eq : (fun u : ℂ => (power m l u).discr) = fun u => (powerD m l).eval u :=
      funext fun u => (powerD_eval m l u).symm
    rw [eq,((powerD m l).hasDerivAt (t:ℂ)).deriv,hR,derivative_mul,eval_add,eval_mul,
      eval_mul,ht,hd,mul_zero,mul_zero,add_zero] at hs
    exact hs rfl
  · have hiff (t : ℝ) (ht : t ≠ 0) :
        (power m l t).discr = 0 ↔ R.eval (t:ℂ) = 0 := by
      rw [← powerD_eval,hR,eval_mul,eval_pow,eval_X,mul_eq_zero]
      exact or_iff_right (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht))
    obtain ⟨_,hp,hq⟩ := power_census m l hm hl
    have a : {t : ℝ | 0 < t ∧ (power m l t).discr = 0} =
        {t : ℝ | 0 < t ∧ R.eval (t:ℂ) = 0} := by
      ext t
      exact and_congr_right fun h => hiff t h.ne'
    have b : {t : ℝ | t < 0 ∧ (power m l t).discr = 0} =
        {t : ℝ | t < 0 ∧ R.eval (t:ℂ) = 0} := by
      ext t
      exact and_congr_right fun h => hiff t h.ne
    rw [← a,← b]
    exact ⟨hp,hq⟩

#check reduced_census

#print axioms reduced_census
end CubicAppell.Census
