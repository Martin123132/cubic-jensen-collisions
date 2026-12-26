import Spatial
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem peel (f : ℂ → ℂ) (h : ℂ) : h * dslope f 0 h = f h - f 0 := by
  simpa using sub_smul_dslope f 0 h

/-- Removing a finite-order zero without losing complex differentiability. -/
theorem divide_power {U : Set ℂ} (hU : U ∈ 𝓝 (0:ℂ)) {c : ℂ} (n : ℕ)
    {f : ℂ → ℂ} (df : DifferentiableOn ℂ f U)
    (lim : Tendsto (fun h => f h / h^n) (𝓝[≠] 0) (𝓝 c)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g 0 = c ∧ ∀ h, f h = h^n * g h := by
  induction n generalizing f with
  | zero =>
    have t : Tendsto f (𝓝[≠] 0) (𝓝 c) := by simpa using lim
    exact ⟨f,df,tendsto_nhds_unique
      ((df.differentiableAt hU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) t,
      fun h => by simp⟩
  | succ n ih =>
    have p : Tendsto (fun h : ℂ => h^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (((tendsto_id : Tendsto (fun h : ℂ => h) (𝓝 0) (𝓝 0)).pow (n+1)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
    have t : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      have m := lim.mul p
      rw [mul_zero] at m
      apply m.congr'
      filter_upwards [self_mem_nhdsWithin] with h hn
      exact div_mul_cancel₀ _ (pow_ne_zero _ (show h ≠ 0 from hn))
    have z : f 0 = 0 := tendsto_nhds_unique
      ((df.differentiableAt hU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) t
    have eq (h : ℂ) : f h = h * dslope f 0 h := by rw [peel,z,sub_zero]
    have lim' : Tendsto (fun h => dslope f 0 h / h^n) (𝓝[≠] 0) (𝓝 c) := by
      apply lim.congr'
      filter_upwards [self_mem_nhdsWithin] with h hn
      have ne : h ≠ 0 := hn
      rw [eq h,pow_succ]
      field_simp
    obtain ⟨g,dg,zg,eg⟩ := ih ((Complex.differentiableOn_dslope hU).mpr df) lim'
    refine ⟨g,dg,zg,fun h => ?_⟩
    rw [eq h,eg,pow_succ]; ring

namespace Charts
variable (Y : Charts)

theorem diff_time (i : Label) : ContDiffAt ℂ 1 (fun h => Y.times h i) 0 := by
  cases i with
  | inl v => exact Y.farC v
  | inr u => exact (contDiffAt_id.pow 2).mul (Y.nearC u)

/-- Exact signed fifth coefficient, no sixth term, and a regular seventh-order remainder. -/
theorem seventh (i : Label) :
    ∃ r : ℂ → ℂ, (∃ U ∈ 𝓝 (0:ℂ), DifferentiableOn ℂ r U) ∧
      ∀ h : ℂ, Y.times h i - Y.times (-h) i = price i * h^5 + h^7 * r h := by
  let f := fun h : ℂ => Y.times h i - Y.times (-h) i
  have cd : ContDiffAt ℂ 1 f 0 := by
    have n : ContDiffAt ℂ 1 (fun h => Y.times h i) (-(0:ℂ)) := by
      simpa using Y.diff_time i
    exact (Y.diff_time i).sub (n.comp 0 contDiffAt_id.neg)
  let U := {h | ContDiffAt ℂ 1 f h}
  have hU : U ∈ 𝓝 (0:ℂ) := cd.eventually (by decide)
  have df : DifferentiableOn ℂ f U :=
    fun _ hx => ((show ContDiffAt ℂ 1 f _ from hx).differentiableAt (by decide)).differentiableWithinAt
  obtain ⟨g,dg,zg,eg⟩ := divide_power hU 5 df (Y.signed i)
  have even (h : ℂ) (ne : h ≠ 0) : g h = g (-h) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 ne)
    have e : f h + f (-h) = 0 := by simp [f]
    rw [eg,eg (-h)] at e
    linear_combination e
  let d := dslope g 0
  have dd : DifferentiableOn ℂ d U := (Complex.differentiableOn_dslope hU).mpr dg
  have t : Tendsto d (𝓝[≠] 0) (𝓝 (d 0)) :=
    (dd.differentiableAt hU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have zz : d 0 = -(d 0) := by
    apply tendsto_nhds_unique t
    apply (t.comp neg_near).neg.congr'
    filter_upwards [self_mem_nhdsWithin] with h hn
    have ne : h ≠ 0 := hn
    change -dslope g 0 (-h) = dslope g 0 h
    apply mul_left_cancel₀ ne
    rw [mul_neg, ← neg_mul,peel g (-h),peel g h,even h ne]
  have dz : d 0 = 0 := by linear_combination zz / 2
  refine ⟨dslope d 0,⟨U,hU,(Complex.differentiableOn_dslope hU).mpr dd⟩,fun h => ?_⟩
  have p : h*d h = g h - price i := by rw [← zg]; exact peel _ _
  have q : h*dslope d 0 h = d h := by rw [peel,dz,sub_zero]
  change f h = _
  rw [eg]
  linear_combination -h^5 * p - h^6 * q

end Charts
end Positions
