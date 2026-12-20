import Discriminant

/- First-order directions of the inverse curve, without a chosen square root of heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology
variable {b : ℂ → ℂ} {a : ℂ}

theorem ray (d : ℂ) (hd : d ≠ 0) :
    Tendsto (fun s : ℝ => (s:ℂ)*d) (𝓝[>] 0) (𝓝[≠] 0) := by
  have hc : Continuous (fun s : ℝ => (s:ℂ)*d) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)) hd

theorem tangent (hb : b 0 = a) (db : HasDerivAt b 1 0) (d : ℂ) (hd : d ≠ 0) :
    Tendsto (fun s : ℝ => (b ((s:ℂ)*d)-a)/(s:ℂ)) (𝓝[>] 0) (𝓝 d) := by
  have h := (db.tendsto_slope_zero.comp (ray d hd)).mul_const d
  rw [one_mul] at h
  refine h.congr (fun s => ?_)
  simp only [Function.comp_apply,zero_add,hb,smul_eq_mul,mul_inv]
  rw [div_eq_mul_inv]
  field_simp

theorem horizontal (hb : b 0 = a) (db : HasDerivAt b 1 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (b (-(s:ℂ))).re < a.re ∧ a.re < (b (s:ℂ)).re := by
  have hp := (Complex.continuous_re.tendsto _).comp (tangent hb db 1 one_ne_zero)
  have hm := (Complex.continuous_re.tendsto _).comp (tangent hb db (-1) (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re)),
    hm.eventually (Iio_mem_nhds (by norm_num : (-1:ℂ).re < 0))] with s hs h1 h2
  have h : 0 < s := hs
  simp only [Function.comp_apply,mul_one,mul_neg,Complex.div_ofReal_re,Complex.sub_re] at h1 h2
  have hl := (div_lt_iff₀ h).mp h2
  rw [zero_mul] at hl
  exact ⟨sub_neg.mp hl,
    sub_pos.mp ((div_pos_iff_of_pos_right h).mp h1)⟩

theorem vertical (hb : b 0 = a) (db : HasDerivAt b 1 0) (ha : a.im = 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (b ((s:ℂ)*Complex.I)).im := by
  have hp := (Complex.continuous_im.tendsto _).comp (tangent hb db Complex.I Complex.I_ne_zero)
  filter_upwards [self_mem_nhdsWithin,
    hp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < Complex.I.im))] with s hs h1
  simp only [Function.comp_apply,Complex.div_ofReal_im,Complex.sub_im,ha,sub_zero] at h1
  exact (div_pos_iff_of_pos_right (show 0 < s from hs)).mp h1

theorem gap_rate (db : HasDerivAt b 1 0) :
    Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  have h := db.tendsto_slope_zero
  have hn : Tendsto (fun s : ℂ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_ne_zero.mpr hs
  have k := ((h.add (h.comp hn)).pow 2).mul_const (-2)
  rw [show ((1:ℂ)+1)^2*(-2) = -8 by norm_num] at k
  refine k.congr (fun s => ?_)
  simp only [Function.comp_apply,smul_eq_mul,zero_add]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp; ring

#print axioms tangent
#print axioms horizontal
#print axioms vertical
#print axioms gap_rate
end CubicAppell.Split
