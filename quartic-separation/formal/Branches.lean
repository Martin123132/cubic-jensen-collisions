import Division
import Chart

/- Complex local normal form. The ball is fixed before s varies. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Filter Topology Metric

theorem normal_form (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ H : Plane → ℂ, AnalyticAt ℂ H (q,a) ∧ H (q,a) = 1 ∧
      ∀ᶠ p : Plane in 𝓝 (q,a), cubic p.1 (n+2) p.2 = 0 ↔
        p.1 = time q (coord a H p) := by
  obtain ⟨r,S,hS,hn,he,h⟩ := division q a n hz hd
  let H := fun p : Plane => 2*r.eval p.2 / S p
  have hR : AnalyticAt ℂ (fun p : Plane => r.eval p.2) (q,a) := by
    simpa only [coe_aeval_eq_eval] using
      (analyticAt_snd (𝕜 := ℂ) (p := (q,a))).aeval_polynomial r
  have hc : AnalyticAt ℂ (fun _ : Plane => (2:ℂ)) (q,a) := analyticAt_const
  refine ⟨H,(hc.mul hR).div hS hn,?_,?_⟩
  · exact (div_eq_one_iff_eq hn).mpr he.symm
  · filter_upwards [hS.continuousAt.eventually_ne hn] with p hp
    have hf : cubic p.1 (n+2) p.2 = (p.1 - time q (coord a H p))*S p := by
      rw [h,time,coord_sq]
      dsimp only [H]
      field_simp
      ring
    rw [hf,mul_eq_zero,or_iff_left hp,sub_eq_zero]

def LocalPair (q a : ℂ) (m : ℕ) (b : ℂ → ℂ) (r : ℝ) (s : ℂ) : Prop :=
  dist (b s) a < r ∧ dist (b (-s)) a < r ∧
  (s ≠ 0 → b s ≠ b (-s)) ∧
  ∀ z : ℂ, dist z a < r → (cubic (time q s) m z = 0 ↔ z = b s ∨ z = b (-s))

theorem parametrization (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ (b : ℂ → ℂ) (r : ℝ), 0 < r ∧ b 0 = a ∧ HasDerivAt b 1 0 ∧
      ∀ᶠ s in 𝓝 0, LocalPair q a (n+2) b r s := by
  obtain ⟨H,hH,h1,hn⟩ := normal_form q a n hz hd
  obtain ⟨b,hb,db,hr,hl⟩ := inverse_curve hH h1
  obtain ⟨U,hU,V,hV,inside⟩ := mem_nhds_prod_iff.mp (hn.and hl)
  obtain ⟨r,hpos,hball⟩ := Metric.mem_nhds_iff.mp hV
  have ht : Tendsto (time q) (𝓝 0) (𝓝 q) := by
    simpa only [time_zero] using (time_deriv q).continuousAt.tendsto
  have hb' : Tendsto b (𝓝 0) (𝓝 a) := by
    simpa only [hb] using db.continuousAt.tendsto
  have neg : Tendsto (fun s : ℂ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have he : ∀ᶠ s in 𝓝 (0:ℂ), dist (b s) a < r ∧ coord a H (time q s,b s) = s :=
    (hb'.eventually (ball_mem_nhds _ hpos)).and hr
  refine ⟨b,r,hpos,hb,db,?_⟩
  filter_upwards [he,neg.eventually he,ht.eventually hU] with s hplus hminus hs
  change dist (b (-s)) a < r ∧ coord a H (time q (-s),b (-s)) = -s at hminus
  rw [time_neg] at hminus
  refine ⟨hplus.1,hminus.1,?_,?_⟩
  · intro hne heq
    have eq := hplus.2
    rw [heq,hminus.2] at eq
    exact hne (by linear_combination -eq/2)
  · intro z hz'
    let p := (time q s,z)
    have hp : p ∈ U ×ˢ V := ⟨hs,hball hz'⟩
    obtain ⟨iff',back⟩ := inside hp
    change cubic (time q s) (n+2) z = 0 ↔ time q s = time q (coord a H (time q s,z)) at iff'
    rw [iff']
    constructor
    · intro htime
      have e : coord a H (time q s,z) ^ 2 = s^2 := by
        unfold time at htime ⊢
        linear_combination 2*htime
      have hx : z = b (coord a H (time q s,z)) := back htime
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with u|u
      · exact Or.inl (hx.trans (congrArg b u))
      · exact Or.inr (hx.trans (congrArg b u))
    · rintro (rfl|rfl)
      · rw [hplus.2]
      · rw [hminus.2,time_neg]

#print axioms normal_form
#print axioms parametrization
end CubicAppell.Split
