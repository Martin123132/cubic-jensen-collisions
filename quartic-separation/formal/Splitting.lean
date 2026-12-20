import SplitHeat

/- A6: local splitting in the original heat variable, in a single fixed disk. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

def Rates (b : ℂ → ℂ) : Prop :=
  Tendsto (fun h : ℝ => (b (step h) - b (-step h))^2 / (h:ℂ))
    (𝓝[>] 0) (𝓝 8) ∧
  Tendsto (fun h : ℝ => (b (step h * Complex.I) - b (-(step h * Complex.I)))^2 / (h:ℂ))
    (𝓝[>] 0) (𝓝 (-8))

theorem rates {b : ℂ → ℂ} (db : HasDerivAt b 1 0) : Rates b := by
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (step h)^2 = 2*(h:ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with h hp
    have hp' : 0 < h := hp
    rw [step,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  constructor
  · have hl := ((gap_rate db).comp real_step).neg
    rw [neg_neg] at hl
    apply hl.congr'
    filter_upwards [hs] with h hh
    simp only [Function.comp_apply,hh]
    rw [show -(2*(h:ℂ))/2 = -(h:ℂ) by ring,div_neg_eq_neg_div,neg_neg]
  · apply ((gap_rate db).comp imag_step).congr'
    filter_upwards [hs] with h hh
    simp only [Function.comp_apply,mul_pow,Complex.I_sq,hh]
    rw [show -(2*(h:ℂ) * -1)/2 = (h:ℂ) by ring]

/-- The disk and the two-sided window are chosen before the heat increment.
    At the central heat the disk contains only the double root. -/
theorem real_splitting (q : ℝ) (n : ℕ) (he : (P (q:ℂ) (n+2)).discr = 0) :
    ∃ (a r δ : ℝ) (b : ℂ → ℂ), 0 < r ∧ 0 < δ ∧
      cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      (∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) ∧
      b 0 = (a:ℂ) ∧ HasDerivAt b 1 0 ∧
      (∀ h : ℝ, 0 < h → h < δ → Across (n+2) q a r b h) ∧ Rates b ∧
      Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  obtain ⟨_,z,hz,hd,ha,hdd,_⟩ := real_event q n he
  have eq : (z.re:ℂ) = z := Complex.ext rfl ha.symm
  rw [← eq] at hz hd hdd
  obtain ⟨b,r,hr,h0,h1,hp⟩ := parametrization _ _ n hz hd
  obtain ⟨δ,hδ,hw⟩ := Metric.mem_nhdsWithin_iff.mp (sides he h0 h1 hp)
  refine ⟨z.re,r,δ,b,hr,hδ,hz,hd,hdd,?_,h0,h1,?_,rates h1,gap_rate h1⟩
  · intro w hw'
    simpa only [time_zero,neg_zero,h0,or_self] using hp.self_of_nhds.2.2.2 w hw'
  · intro h hpos hh
    exact hw ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq,abs_of_pos hpos] using hh),hpos⟩

#print axioms rates
#print axioms real_splitting
end CubicAppell.Split
