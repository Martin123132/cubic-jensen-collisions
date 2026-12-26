import Dilation
import Symmetric

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem scaled_entries {r : ℝ} (hr : 0 < r) {u : Rank.Times} {x : Source}
    (h : entries u = (sample x).roots) :
    entries (fun i => (r:ℂ)^2 * u i) = (sample (dilate r x)).roots := by
  apply entries_of_eval
  intro w
  have h₂ := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
  obtain ⟨z,rfl⟩ : ∃ z, w = (r:ℂ)^2 * z := ⟨w / (r:ℂ)^2, (mul_div_cancel₀ w h₂).symm⟩
  rw [record_scaling,entries_eval (sample_shape x).1 h]
  simp only [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul]

theorem scale_dist {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (a b : ℂ) :
    dist ((r:ℂ)^j * a) ((r:ℂ)^j * b) = r^j * dist a b := by
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr]

theorem scale_upper {r : ℝ} (hr : 0 < r) (x y : Source) :
    timing (dilate r x) (dilate r y) ≤ r^2 * timing x y := by
  obtain ⟨u,v,hu,hv,h⟩ := Rank.common_lists x y
  have he := (optimal_time x y).1
  rw [timing,bottleneck]
  apply csInf_le ⟨0,fun _ h => h.1⟩
  refine ⟨mul_nonneg (sq_nonneg _) he,?_⟩
  rw [← scaled_entries hr hu,← scaled_entries hr hv]
  apply entries_match
  intro i
  rw [scale_dist hr.le]
  exact mul_le_mul_of_nonneg_left ((dist_pi_le_iff he).mp h i) (sq_nonneg _)

/-- The optimal price scales exactly, with multiplicities retained. -/
theorem timing_scaling {r : ℝ} (hr : 0 < r) (x y : Source) :
    timing (dilate r x) (dilate r y) = r^2 * timing x y := by
  refine le_antisymm (scale_upper hr x y) ?_
  have h := scale_upper (inv_pos.mpr hr) (dilate r x) (dilate r y)
  rw [cancel_dilation hr.ne',cancel_dilation hr.ne',inv_pow,← div_eq_inv_mul,
    le_div_iff₀ (pow_pos hr 2), mul_comm] at h
  exact h

theorem collapsed_record : sample 0 = X^15 := by
  simp [sample_eq,Sextic.rho,Sextic.r0,Sextic.r1,Sextic.r2,Sextic.r3,Sextic.r4,Sextic.r5,Sextic.r6,Sextic.r7,Sextic.r8,Sextic.r9,Sextic.r10,Sextic.r11,Sextic.r12,Sextic.r13,Sextic.r14,Sextic.r15]

theorem collapsed_times : (sample 0).roots = 15 • ({0} : Multiset ℂ) := by
  rw [collapsed_record,roots_X_pow]

end Global
end Timing
