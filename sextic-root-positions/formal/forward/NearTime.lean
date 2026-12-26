import TopTime
import JetPrice

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem unit_cover (hn : 2 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : Tuple n, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ t ∈ (spec v).roots, ∃ q ∈ (spec u).roots, dist t q ≤ B * dist u v ^ exponent n := by
  obtain ⟨L,hl,line⟩ := linear_price hn
  obtain ⟨D,hd,pow⟩ := power_price hl hn
  obtain ⟨C,hc,hit⟩ := trial_time n hn
  refine ⟨C*D,mul_nonneg hc.le hd,?_⟩
  intro u v hu hv t ht
  have hp : 0 < n := by omega
  obtain ⟨x,j,k⟩ := extract hp (u := v) (t := t) ((mem_roots (spec_ne hn v)).mp ht)
  obtain ⟨q,⟨h,_⟩,hq⟩ := hit (src u) t x (src_monic u) (src_degree u)
  rw [← rec_discr (src_monic u) (by rwa [src_degree])] at h
  refine ⟨q,(mem_roots (spec_ne hn u)).mpr h,?_⟩
  have bd : dist u v ≤ 2 :=
    (dist_le_norm_add_norm u v).trans ((add_le_add hu hv).trans (by norm_num))
  have e := pow _ _ _ (norm_nonneg _) (norm_nonneg _) dist_nonneg bd
    (line u v hu hv (t,x) j k)
  rw [dist_comm,mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left e hc.le)

theorem dist_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (x y : E) : dist (c • x) (c • y) = ‖c‖ * dist x y := by
  rw [dist_eq_norm_sub,← smul_sub,norm_smul,dist_eq_norm_sub]

theorem root_change (hn : 2 ≤ n) (u : Tuple n) {c : ℂ} (hc : c ≠ 0) (t : ℂ) :
    c^2*t ∈ (spec (c • u)).roots ↔ t ∈ (spec u).roots := by
  rw [mem_roots (spec_ne hn _),mem_roots (spec_ne hn _),IsRoot,IsRoot,
    spec_scale (by omega) u hc,mul_eq_zero]
  simp [pow_ne_zero _ hc]

theorem cancel_scale {R : ℝ} (hr : 0 < R) {d e B a : ℝ} (hd : 0 ≤ d)
    (h : (R⁻¹)^2 * e ≤ B * (R⁻¹*d)^a) :
    e ≤ B * R^((2:ℝ)-a) * d^a := by
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) hd,Real.inv_rpow hr.le,inv_pow,
    inv_mul_le_iff₀ (pow_pos hr _)] at h
  apply h.trans_eq
  rw [Real.rpow_sub hr,Real.rpow_two]
  ring

/-- Pointwise support cover, with the original parabolic scaling. -/
theorem global_cover (hn : 2 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (u v : Tuple n), 0 ≤ R → ‖u‖ ≤ R → ‖v‖ ≤ R →
      ∀ t ∈ (spec v).roots, ∃ q ∈ (spec u).roots,
        dist t q ≤ B * R^((2:ℝ)-exponent n) * dist u v ^ exponent n := by
  obtain ⟨B,hb,go⟩ := unit_cover hn
  refine ⟨B,hb,?_⟩
  intro R u v hr hu hv t ht
  rcases hr.eq_or_lt with e|pos
  · subst R
    have eq := (norm_le_zero_iff.mp hu).trans (norm_le_zero_iff.mp hv).symm
    subst v
    exact ⟨t,ht,by rw [dist_self]; positivity⟩
  let c : ℂ := (R : ℂ)⁻¹
  have ne : c ≠ 0 := inv_ne_zero (by exact_mod_cast pos.ne')
  have normc : ‖c‖ = R⁻¹ := by simp [c,abs_of_pos pos]
  have down (x : Tuple n) (hx : ‖x‖ ≤ R) : ‖c • x‖ ≤ 1 := by
    rwa [norm_smul,normc,inv_mul_le_iff₀ pos,mul_one]
  obtain ⟨s,hs,he⟩ := go _ _ (down u hu) (down v hv) _ ((root_change hn v ne t).mpr ht)
  obtain ⟨q,rfl⟩ : ∃ q, s = c^2*q := ⟨s/c^2,(mul_div_cancel₀ _ (pow_ne_zero _ ne)).symm⟩
  refine ⟨q,(root_change hn u ne q).mp hs,cancel_scale pos dist_nonneg ?_⟩
  change dist ((c^2) • t) ((c^2) • q) ≤ _ at he
  rwa [dist_dilate,dist_dilate,norm_pow,normc] at he

end Forward
