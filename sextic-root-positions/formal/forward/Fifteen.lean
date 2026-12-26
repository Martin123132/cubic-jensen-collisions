import Outer
import Inner
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000


abbrev Far := ↥W.roots.toFinset
abbrev Near := ↥A.roots.toFinset
abbrev Label := Far ⊕ Near

theorem fifteen : Fintype.card Label = 15 := by
  simp only [Label, Far, Near, Fintype.card_sum, Fintype.card_coe, five_outer, ten_inner]

theorem far_eq (v : Far) : W.eval (v : ℂ) = 0 :=
  isRoot_of_mem_roots (Multiset.mem_toFinset.mp v.property)

theorem near_eq (u : Near) : A.eval (u : ℂ) = 0 :=
  isRoot_of_mem_roots (Multiset.mem_toFinset.mp u.property)

def price : Label → ℂ
  | .inl v => priceW v
  | .inr u => priceA u

theorem price_ne (i : Label) : price i ≠ 0 := by
  cases i with
  | inl v => exact priceW_ne (far_eq v)
  | inr u => exact priceA_ne (near_eq u)

theorem positive_price : 0 < ‖price‖ := by
  have hn : Nonempty Label := Fintype.card_pos_iff.mp (by rw [fifteen]; decide)
  obtain ⟨i⟩ := hn
  exact lt_of_lt_of_le (norm_pos_iff.mpr (price_ne i)) (norm_le_pi_norm price i)

/-- The inner functions use s, not the original heat t. -/
structure Charts where
  far : Far → ℂ → ℂ
  near : Near → ℂ → ℂ
  far0 : ∀ v, far v 0 = v
  near0 : ∀ u, near u 0 = u
  farC : ∀ v, ContDiffAt ℂ 1 (far v) 0
  nearC : ∀ u, ContDiffAt ℂ 1 (near u) 0
  outer_eq : ∀ v, ∀ᶠ h in 𝓝 0, outer h (far v h) = 0
  inner_eq : ∀ u, ∀ᶠ h in 𝓝 0, inner h (near u h) = 0
  outer_law : ∀ v, Tendsto (fun h => (far v h - far v (-h)) / h^5)
    (𝓝[≠] 0) (𝓝 (priceW v))
  inner_law : ∀ u, Tendsto (fun h => (near u h - near u (-h)) / h^3)
    (𝓝[≠] 0) (𝓝 (priceA u))

theorem build_charts : Nonempty Charts := by
  choose f hf using fun v : Far => branchOuter (far_eq v)
  choose g hg using fun u : Near => branchInner (near_eq u)
  exact ⟨⟨f,g,fun v => (hf v).1, fun u => (hg u).1,
    fun v => (hf v).2.1, fun u => (hg u).2.1,
    fun v => (hf v).2.2.1, fun u => (hg u).2.2.1,
    fun v => (hf v).2.2.2, fun u => (hg u).2.2.2⟩⟩

namespace Charts
variable (Y : Charts)

def times (h : ℂ) : Label → ℂ
  | .inl v => Y.far v h
  | .inr u => h^2 * Y.near u h

theorem signed (i : Label) :
    Tendsto (fun h => (Y.times h i - Y.times (-h) i) / h^5)
      (𝓝[≠] 0) (𝓝 (price i)) := by
  cases i with
  | inl v => exact Y.outer_law v
  | inr u =>
    apply (Y.inner_law u).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have ne : h ≠ 0 := hh
    unfold times
    field_simp

/-- Simultaneous convergence in the sup norm of all fifteen signed entries. -/
theorem vector_limit :
    Tendsto (fun h => (h^5)⁻¹ • (Y.times h - Y.times (-h)))
      (𝓝[≠] (0:ℂ)) (𝓝 price) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul] using Y.signed i

def cost (h : ℂ) : ℝ := ‖Y.times h - Y.times (-h)‖

theorem cost_limit :
    Tendsto (fun h => Y.cost h / ‖h‖^5) (𝓝[≠] (0:ℂ)) (𝓝 ‖price‖) := by
  simpa only [cost, norm_smul, norm_inv, norm_pow, div_eq_inv_mul] using Y.vector_limit.norm

theorem cost_small :
    Tendsto (fun h => Y.cost h / ‖h‖^2) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have hn : Tendsto (fun h => ‖h‖^3) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (fun h : ℂ => h) (𝓝 0) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).norm.pow 3)
  have hm := Y.cost_limit.mul hn
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ne : h ≠ 0 := hh
  change Y.cost h / ‖h‖^5 * ‖h‖^3 = _
  field_simp

theorem far_limit (v : Far) :
    Tendsto (Y.far v) (𝓝 0) (𝓝 (v : ℂ)) := by
  simpa only [Y.far0] using (Y.farC v).continuousAt.tendsto

theorem near_limit (u : Near) :
    Tendsto (Y.near u) (𝓝 0) (𝓝 (u : ℂ)) := by
  simpa only [Y.near0] using (Y.nearC u).continuousAt.tendsto

theorem unscaled (i : Label) :
    Tendsto (fun h => Y.times h i) (𝓝 0) (𝓝 (Y.times 0 i)) := by
  cases i with
  | inl v => exact (Y.farC v).continuousAt.tendsto
  | inr u => exact (tendsto_id.pow 2).mul (Y.nearC u).continuousAt.tendsto

theorem cost_zero : Tendsto Y.cost (𝓝 0) (𝓝 0) := by
  have c : ContinuousAt Y.times 0 :=
    continuousAt_pi.mpr (fun i => Y.unscaled i)
  unfold cost
  simpa only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply, id_eq, neg_zero, sub_self, norm_zero] using
    (c.sub (c.comp_of_eq (continuousAt_id.neg) (by simp))).norm.tendsto

theorem off_base {i j : Label} (hne : Y.times 0 i ≠ Y.times 0 j) :
    ∀ᶠ h in 𝓝 (0:ℂ), Y.cost h < dist (Y.times h i) (Y.times (-h) j) := by
  have neg : Tendsto (fun h : ℂ => -h) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun h : ℂ => h) (𝓝 0) (𝓝 0)).neg
  exact Y.cost_zero.eventually_lt ((Y.unscaled i).dist ((Y.unscaled j).comp neg))
    (dist_pos.mpr hne)

theorem off_near {u v : Near} (hne : u ≠ v) :
    ∀ᶠ h in 𝓝[≠] (0:ℂ),
      Y.cost h < dist (Y.times h (.inr u)) (Y.times (-h) (.inr v)) := by
  have neg : Tendsto (fun h : ℂ => -h) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun h : ℂ => h) (𝓝 0) (𝓝 0)).neg
  have hd := ((Y.near_limit u).dist ((Y.near_limit v).comp neg)).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have pos : 0 < dist (u:ℂ) (v:ℂ) := dist_pos.mpr (fun e => hne (Subtype.ext e))
  filter_upwards [self_mem_nhdsWithin,Y.cost_small.eventually_lt hd pos] with h hh dh
  have ne : h ≠ 0 := hh
  have hp : 0 < ‖h‖^2 := by positivity
  change Y.cost h / ‖h‖^2 < dist (Y.near u h) (Y.near v (-h)) at dh
  simp only [times,neg_sq,dist_eq_norm_sub,← mul_sub,norm_mul,norm_pow]
  rw [dist_eq_norm_sub] at dh
  rwa [mul_comm, ← div_lt_iff₀ hp]

theorem off_diagonal :
    ∀ᶠ h in 𝓝[≠] (0:ℂ), ∀ i j, i ≠ j →
      Y.cost h < dist (Y.times h i) (Y.times (-h) j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => False.elim (h he)
  suffices ∀ᶠ h in 𝓝[≠] (0:ℂ),
      Y.cost h < dist (Y.times h i) (Y.times (-h) j) from this.mono fun _ a _ => a
  cases i with
  | inl v =>
    apply (Y.off_base _).filter_mono nhdsWithin_le_nhds
    cases j with
    | inl w => simpa only [times,Y.far0] using
        (show (v:ℂ) ≠ (w:ℂ) from fun e => he (congrArg Sum.inl (Subtype.ext e)))
    | inr w => simpa [times,Y.far0] using nzW (far_eq v)
  | inr u =>
    cases j with
    | inl v =>
      apply (Y.off_base _).filter_mono nhdsWithin_le_nhds
      simpa [times,Y.far0] using (nzW (far_eq v)).symm
    | inr w => exact Y.off_near (fun e => he (congrArg Sum.inr e))

end Charts
end Positions
