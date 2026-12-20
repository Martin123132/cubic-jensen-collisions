import QuarticProduct

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

/-- A punctured complex limit with a nonzero leading coefficient.
    Unlike a norm estimate, it carries both the order and the absence of cancellation. -/
def Exact (f : ℂ → ℂ) (k : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => f z / z^k) (𝓝[≠] 0) (𝓝 c)

namespace Exact
variable {f g : ℂ → ℂ} {m n : ℕ}

theorem of_zero (hf : ContinuousAt f 0) (h : f 0 ≠ 0) : Exact f 0 :=
  ⟨f 0,h,by simpa using hf.continuousWithinAt (s := {0}ᶜ) |>.tendsto⟩

theorem const {a : ℂ} (ha : a ≠ 0) : Exact (fun _ => a) 0 :=
  of_zero continuousAt_const ha

theorem of_one {a : ℂ} (hf : HasDerivAt f a 0) (h : f 0 = 0) (ha : a ≠ 0) :
    Exact f 1 := by
  refine ⟨a,ha,?_⟩
  simpa [smul_eq_mul,h,div_eq_mul_inv,mul_comm] using hf.tendsto_slope_zero

theorem mul (hf : Exact f m) (hg : Exact g n) : Exact (fun z => f z*g z) (m+n) := by
  obtain ⟨a,ha,ta⟩ := hf
  obtain ⟨b,hb,tb⟩ := hg
  exact ⟨a*b,mul_ne_zero ha hb,by simpa only [div_mul_div_comm,pow_add] using ta.mul tb⟩

theorem prod {ι : Type} (t : Finset ι) (F : ι → ℂ → ℂ) (k : ι → ℕ)
    (hf : ∀ i ∈ t, Exact (F i) (k i)) :
    Exact (fun z => ∏ i ∈ t, F i z) (∑ i ∈ t, k i) := by
  induction t using Finset.induction_on with
  | empty => simpa using const (a := 1) one_ne_zero
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem congr (hf : Exact f m) (he : f =ᶠ[𝓝[≠] 0] g) : Exact g m := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a,ha,h.congr' ?_⟩
  filter_upwards [he] with z hz
  rw [hz]

theorem eventually_ne (hf : Exact f m) : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 := by
  obtain ⟨a,ha,h⟩ := hf
  filter_upwards [h.eventually_ne ha] with z hz
  exact fun he => hz (by simp [he])

theorem not_lt (hf : Exact f m) (hg : Exact f n) (hm : m < n) : False := by
  obtain ⟨a,ha,ta⟩ := hf
  obtain ⟨b,_,tb⟩ := hg
  have h0 : Tendsto (fun z : ℂ => z^(n-m)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (show n-m ≠ 0 by omega)] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).pow (n-m))
  have tz : Tendsto (fun z => f z / z^m) (𝓝[≠] 0) (𝓝 (b*0)) := by
    apply (tb.mul h0).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    change f z / z^n * z^(n-m) = _
    rw [pow_sub₀ _ hn hm.le]
    field_simp
  rw [mul_zero] at tz
  exact ha (tendsto_nhds_unique ta tz)

theorem unique (hf : Exact f m) (hg : Exact f n) : m = n :=
  le_antisymm (le_of_not_gt (hg.not_lt hf)) (le_of_not_gt (hf.not_lt hg))

theorem polynomial {p : ℂ[X]} (h : Exact (fun z => p.eval z) m) :
    p ≠ 0 ∧ p.rootMultiplicity 0 = m := by
  have hp : p ≠ 0 := by
    obtain ⟨z,hz⟩ := h.eventually_ne.exists
    exact fun he => hz (by simp [he])
  obtain ⟨g,he,hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have hn : g.eval 0 ≠ 0 := fun hz => hg (dvd_iff_isRoot.mpr hz)
  refine ⟨hp,Exact.unique ?_ h⟩
  refine ⟨g.eval 0,hn,?_⟩
  apply ((g.hasDerivAt (0:ℂ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  change g.eval z = p.eval z / _
  conv_rhs => lhs; rw [he,eval_mul,eval_pow,eval_sub,eval_C,eval_X,sub_zero]
  field_simp

end Exact
#print axioms Exact.polynomial

end CubicAppell.Quartic
