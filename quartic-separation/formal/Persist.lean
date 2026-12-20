import Family
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem one_zero {f g : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x, HasDerivAt f (g x) x) (ha : f a < 0) (hb : 0 < f b)
    (hn : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc h.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  have h1 := lt_of_le_of_ne hx.1 (fun he => ha.ne ((congrArg f he).trans hz))
  have h2 := lt_of_le_of_ne hx.2 (fun he => hb.ne (hz.symm.trans (congrArg f he)))
  refine ⟨x,⟨⟨h1,h2⟩,hz⟩,?_⟩
  have hno : ∀ u v, a < u → v < b → u < v → f u = f v → False := by
    intro u v hu hv huv he
    obtain ⟨w,hw,he'⟩ := exists_hasDerivAt_eq_zero huv hc.continuousOn he (fun y _ => hd y)
    exact hn w ⟨hu.trans hw.1,hw.2.trans hv⟩ he'
  rintro y ⟨hy,hy'⟩
  exact le_antisymm (le_of_not_gt fun ht => hno x y h1 hy.2 ht (hz.trans hy'.symm))
    (le_of_not_gt fun ht => hno y x hy.1 h2 ht (hy'.trans hz.symm))

theorem persist {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (F t) (G t x) x)
    {q x : ℝ} (hz : F q x = 0) (hne : G q x ≠ 0)
    {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∃ V : Set ℝ, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      ∀ᶠ t in 𝓝 q, ∃! y, y ∈ V ∧ F t y = 0 := by
  let D := G q x
  have hD : D ≠ 0 := hne
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (q,x), G p.1 p.2 ≠ 0 := hg.continuousAt.eventually_ne hne
  obtain ⟨A,hA,B,hB,hi⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hB)
  have hh : ∀ᶠ y in 𝓝 x, dist y x < r := Metric.ball_mem_nhds _ hr
  have dh : ∀ t y, HasDerivAt (fun z => D*F t z) (D*G t y) y :=
    fun t y => (hd t y).const_mul _
  obtain ⟨hl,hu'⟩ := change_sign (dh q x) (by simp [hz])
    (by change 0 < D*D; exact mul_self_pos.mpr hD)
  obtain ⟨a,ha,had,hal⟩ := (hl.and ((hh.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  obtain ⟨b,hb,hbd,hbl⟩ := (hu'.and ((hh.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  have ha' : a < x := hal
  have hb' : x < b := hbl
  have hi' : Set.Ioo a b ⊆ U ∩ B := by
    intro y hy
    apply hr'
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    rw [Real.dist_eq,abs_lt] at had hbd
    exact ⟨had.1.trans (by linarith [hy.1]), by linarith [hy.2,hbd.2]⟩
  refine ⟨Set.Ioo a b,⟨ha',hb'⟩,isOpen_Ioo,fun y h => (hi' h).1,?_⟩
  have ct (y : ℝ) : Continuous (fun t => D*F t y) :=
    continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
  filter_upwards [hA,(ct a).continuousAt.eventually (Iio_mem_nhds ha),
    (ct b).continuousAt.eventually (Ioi_mem_nhds hb)] with t ht hta htb
  have hx := one_zero (ha'.trans hb') (dh t) hta htb (fun y hy =>
    mul_ne_zero hD (hi (show (t,y) ∈ A ×ˢ B from ⟨ht,(hi' hy).2⟩)))
  simpa only [mul_eq_zero,hD,false_or] using hx

#print axioms persist
end CubicAppell.Census
