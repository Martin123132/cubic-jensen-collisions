import JointRadius

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Sextic Positions Timing Slice
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {p q : ℂ[X]} {r K : ℝ}

def UnitRule (K : ℝ) := ∀ p q : ℂ[X], Sext p → Sext q →
    Inside p 1 → Inside q 1 → Touch p 1 → space p q ^ 5 ≤ K * time p q

def Rule (K : ℝ) := ∀ (p q : ℂ[X]) (R : ℝ), Sext p → Sext q →
    Inside p R → Inside q R → space p q ^ 5 ≤ K * R^3 * time p q

theorem down (hr : 0 < r) (b : Inside p r) :
    Inside (p.scaleRoots (r:ℂ)⁻¹) 1 := by
  have hn := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  intro z hz
  rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hn)] at hz
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    inv_mul_le_iff₀ hr,mul_one]
  exact b w hw

theorem boundary (hr : 0 < r) (e : Touch p r) :
    Touch (p.scaleRoots (r:ℂ)⁻¹) 1 := by
  have hn := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  obtain ⟨z,hz,nz⟩ := e
  refine ⟨(r:ℂ)⁻¹*z,?_,?_⟩
  · rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hn)]
    exact Multiset.mem_map_of_mem _ hz
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,nz,inv_mul_cancel₀ hr.ne']

theorem restore (u : UnitRule K) (hp : Sext p) (hq : Sext q) (bp : Inside p r)
    (bq : Inside q r) (hr : 0 < r) (e : Touch p r) :
    space p q ^ 5 ≤ K * r^3 * time p q := by
  have hn := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  have m := u _ _ (scale_sext hp _) (scale_sext hq _) (down hr bp) (down hr bq) (boundary hr e)
  rw [space_scale (hp.2.1.trans hq.2.1.symm) hn,time_scale hp hq hn,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at m
  field_simp at m
  linarith

theorem unrestricted (k : 0 ≤ K) (u : UnitRule K) : Rule K := by
  intro p q R hp hq bp bq
  obtain ⟨s,hs,a,b,side⟩ := joint hp hq
  have le : s ≤ R := by
    rcases side with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · exact bp z hz
    exact bq z hz
  have small : space p q ^ 5 ≤ K * s^3 * time p q := by
    rcases hs.eq_or_lt with h|h
    · subst s
      rw [at_origin hp hq a b]; norm_num
    rcases side with e|e
    · exact restore u hp hq a b h e
    rw [space_comm hp hq,time_comm hp hq]
    exact restore u hq hp b a h e
  exact small.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs le 3) k) (time_nonneg hp hq))

theorem fifth_root (h : Rule K) (k : 0 ≤ K) {R : ℝ} (hr : 0 ≤ R)
    (hp : Sext p) (hq : Sext q) (bp : Inside p R) (bq : Inside q R) :
    space p q ≤ (K*R^3)^((1:ℝ)/5) * (time p q)^((1:ℝ)/5) := by
  have m := time_nonneg hp hq
  have b : 0 ≤ K * R^3 * time p q := by positivity
  rw [← Real.mul_rpow (by positivity) m]
  apply (pow_le_pow_iff_left₀ (space_nonneg hp hq) (Real.rpow_nonneg b _) (by decide : (5:ℕ) ≠ 0)).mp
  have e := Real.rpow_inv_natCast_pow b (by decide : (5:ℕ) ≠ 0)
  norm_num at e
  rw [e]
  exact h _ _ _ hp hq bp bq

end Inverse
