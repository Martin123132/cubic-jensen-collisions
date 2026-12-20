import Pair
import Directions

/- Parametrize all sufficiently small positive heat increments, not a subsequence. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology
open scoped ComplexConjugate

def step (h : ℝ) : ℂ := Real.sqrt (2*h)

theorem step_limit : Tendsto (fun h : ℝ => Real.sqrt (2*h)) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Continuous (fun t : ℝ => Real.sqrt (2*t)) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    exact Real.sqrt_pos.mpr (by positivity)

theorem real_step : Tendsto step (𝓝[>] 0) (𝓝[≠] 0) := by
  change Tendsto (fun h : ℝ => ((Real.sqrt (2*h)):ℂ)) _ _
  simpa only [Function.comp_def,mul_one] using (ray 1 one_ne_zero).comp step_limit

theorem imag_step : Tendsto (fun h => step h * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) :=
  (ray Complex.I Complex.I_ne_zero).comp step_limit

theorem times (q h : ℝ) (hp : 0 < h) :
    time q (step h) = ((q-h:ℝ):ℂ) ∧ time q (step h * Complex.I) = ((q+h:ℝ):ℂ) := by
  have hs : (step h)^2 = 2*(h:ℂ) := by
    rw [step,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  unfold time
  rw [mul_pow,Complex.I_sq,hs,Complex.ofReal_sub,Complex.ofReal_add]
  constructor <;> ring

def Straddles (a : ℝ) (x y : ℂ) : Prop :=
  x.im = 0 ∧ y.im = 0 ∧ y.re < a ∧ a < x.re

def OffLine (u v : ℂ) : Prop := 0 < u.im ∧ v = conj u ∧ v.im < 0

def Across (m : ℕ) (q a r : ℝ) (b : ℂ → ℂ) (h : ℝ) : Prop :=
  PairAt m a r ((q-h:ℝ):ℂ) (b (step h)) (b (-step h)) ∧
  Straddles a (b (step h)) (b (-step h)) ∧
  PairAt m a r ((q+h:ℝ):ℂ) (b (step h * Complex.I)) (b (-(step h * Complex.I))) ∧
  OffLine (b (step h * Complex.I)) (b (-(step h * Complex.I)))

theorem sides {q a r : ℝ} {n : ℕ} {b : ℂ → ℂ}
    (he : (P (q:ℂ) (n+2)).discr = 0)
    (hb : b 0 = (a:ℂ)) (db : HasDerivAt b 1 0)
    (hl : ∀ᶠ s in 𝓝 0, LocalPair q a (n+2) b r s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Across (n+2) q a r b h := by
  have ht : Tendsto (time q) (𝓝 (0:ℂ)) (𝓝 (q:ℂ)) := by
    simpa only [time_zero] using (time_deriv q).continuousAt.tendsto
  have pairs : ∀ᶠ s : ℂ in 𝓝[≠] 0, PairAt (n+2) a r (time q s) (b s) (b (-s)) := by
    filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds,
      (ht.eventually (isolated q n he)).filter_mono nhdsWithin_le_nhds] with s hs hloc hi
    have hs' : s ≠ 0 := hs
    have hne : time q s ≠ (q:ℂ) := by
      intro heq
      unfold time at heq
      have hx : s^2 / 2 = 0 := by linear_combination -heq
      exact (div_ne_zero (pow_ne_zero 2 hs') (by norm_num : (2:ℂ) ≠ 0)) hx
    exact ⟨hloc.1,hloc.2.1,hloc.2.2.1 hs',hi hne,hloc.2.2.2⟩
  filter_upwards [self_mem_nhdsWithin,real_step.eventually pairs,imag_step.eventually pairs,
    step_limit.eventually (horizontal hb db),step_limit.eventually (vertical hb db rfl)]
    with h hp hm hu hx hy
  obtain ⟨tm,tp⟩ := times q h hp
  rw [tm] at hm
  rw [tp] at hu
  change (b (-step h)).re < a ∧ a < (b (step h)).re at hx
  have hr := both_real hm (hx.1.trans hx.2).ne'
  exact ⟨hm,⟨hr.1,hr.2,hx⟩,hu,⟨hy,conjugate_pair hu hy⟩⟩

#print axioms times
#print axioms sides
end CubicAppell.Split
