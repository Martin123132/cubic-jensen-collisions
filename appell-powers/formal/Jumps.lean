import TopPair
import Mathlib.Topology.Connected.TotallyDisconnected

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def Jump (f : ℝ → ℤ) (x : ℝ) (d : ℤ) : Prop :=
  (∀ᶠ y in 𝓝[<] x, f y = f x) ∧ (∀ᶠ y in 𝓝[>] x, f y = f x + d)

def cut (S : Finset ℝ) (x : ℝ) : ℤ := ∑ y ∈ S, if y < x then 1 else 0

theorem cut_jump (S : Finset ℝ) (x : ℝ) :
    Jump (cut S) x (if x ∈ S then 1 else 0) := by
  have h : ∀ᶠ t in 𝓝 x, ∀ y ∈ S, y ≠ x → (y < t ↔ y < x) := by
    rw [eventually_all_finset]
    intro y _
    rcases lt_trichotomy y x with hl|he|hr
    · filter_upwards [Ioi_mem_nhds hl] with t ht
      exact fun _ => iff_of_true ht hl
    · exact Eventually.of_forall fun _ hy => (hy he).elim
    · filter_upwards [Iio_mem_nhds hr] with t ht
      exact fun _ => iff_of_false (not_lt.mpr (le_of_lt ht)) hr.not_gt
  constructor
  · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hh
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : y = x
    · have htx : t < x := ht
      simp [he,htx.not_gt]
    · simp only [hh y hy he]
  · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hh
    have e : (if x ∈ S then (1:ℤ) else 0) = ∑ y ∈ S, if y = x then 1 else 0 :=
      (Finset.sum_ite_eq' S x (fun _ => (1:ℤ))).symm
    unfold cut
    rw [e,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : y = x
    · have htx : x < t := ht
      simp [he,htx]
    · simp only [hh y hy he,he,↓reduceIte,add_zero]

theorem cut_bot (S : Finset ℝ) : ∀ᶠ x in atBot, cut S x = 0 := by
  obtain ⟨b,hb⟩ := S.bddBelow
  filter_upwards [eventually_le_atBot b] with x hx
  exact Finset.sum_eq_zero fun y hy => by simp [not_lt.mpr (hx.trans (hb hy))]

theorem cut_top (S : Finset ℝ) : ∀ᶠ x in atTop, cut S x = S.card := by
  obtain ⟨b,hb⟩ := S.bddAbove
  filter_upwards [eventually_gt_atTop b] with x hx
  unfold cut
  rw [Finset.sum_boole, Finset.filter_true_of_mem (fun y hy => lt_of_le_of_lt (hb hy) hx)]

theorem cut_left (S : Finset ℝ) (h : ∀ x ∈ S, x < 0) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), cut S t = S.card := by
  filter_upwards [(cut_jump S 0).1] with t ht
  rw [ht,cut,Finset.sum_boole,Finset.filter_true_of_mem h]

theorem flat {U : Set ℝ} (hU : IsPreconnected U) {f : ℝ → ℤ}
    (hf : ∀ x ∈ U, Jump f x 0) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y := by
  apply hU.constant _ hx hy
  intro z hz
  obtain ⟨hl,hr⟩ := hf z hz
  rw [eventually_nhdsWithin_iff] at hl hr
  have he : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [hl,hr] with t h1 h2
    rcases lt_trichotomy t z with h|h|h
    · exact h1 h
    · exact congrArg f h
    · exact (h2 h).trans (add_zero _)
  exact (continuousAt_const.congr he.symm).continuousWithinAt

theorem balance {U : Set ℝ} (hU : IsPreconnected U) {f : ℝ → ℤ} {A B : Finset ℝ}
    (hf : ∀ x ∈ U, Jump f x ((if x ∈ B then 1 else 0) - (if x ∈ A then 1 else 0)))
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    f x + cut A x - cut B x = f y + cut A y - cut B y := by
  apply flat hU (f := fun t => f t + cut A t - cut B t) _ hx hy
  intro t ht
  obtain ⟨hl,hr⟩ := hf t ht
  constructor
  · filter_upwards [hl,(cut_jump A t).1,(cut_jump B t).1] with u h i j
    simp only [h,i,j]
  · filter_upwards [hr,(cut_jump A t).2,(cut_jump B t).2] with u h i j
    rw [h,i,j]; ring

#print axioms cut_jump
#print axioms flat
#print axioms balance
end CubicAppell.Census
