import Boxes
import Confine

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open scoped Classical

def region (c d : ℝ) (m : ℕ) (D : Set ℝ) := (rootsR c d m).filter (· ∈ D)

theorem in_region (c d : ℝ) (m : ℕ) (D : Set ℝ) (x : ℝ) :
    x ∈ region c d m D ↔ val c d m x = 0 ∧ x ∈ D := by simp [region]

theorem stable {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    (D : Set ℝ) (hD : IsClosed D)
    (hs : ∀ x ∈ D, val (c q) (d q) m x = 0 →
      (W (c q) (d q) m).derivative.eval x ≠ 0 ∧ D ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 q, (region (c t) (d t) m D).card = (region (c q) (d q) m D).card := by
  let S := region (c q) (d q) m D
  obtain ⟨V,hV,hdis,hbox⟩ := boxes
    (F := fun t => val (c t) (d t) m)
    (G := fun t x => (W (c t) (d t) m).derivative.eval x)
    (val_cont (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd m)
    (deriv_cont hc hd m) (fun t x => (W (c t) (d t) m).hasDerivAt x) q S D
    (by
      intro x hx
      obtain ⟨hz,hi⟩ := (in_region _ _ _ _ _).mp hx
      exact ⟨hz,hs x hi hz⟩)
  let U := ⋃ x ∈ S, V x
  have hU : IsOpen U := isOpen_iUnion fun x => isOpen_iUnion fun hx => (hV x hx).2.1
  have hc' := cover hc hd m q hD hU (by
    intro x hx hz
    have he := (in_region _ _ _ _ _).mpr ⟨hz,hx⟩
    exact Set.mem_iUnion₂.mpr ⟨x,he,(hV x he).1⟩)
  filter_upwards [hbox,hc'] with t ht he
  symm
  apply boxes_card hdis
  · intro x hx
    obtain ⟨y,⟨hy,hz⟩,huniq⟩ := ht x hx
    refine ⟨y,⟨hy,(in_region _ _ _ _ _).mpr ⟨hz,(hV x hx).2.2 hy⟩⟩,?_⟩
    rintro z ⟨h1,h2⟩
    exact huniq z ⟨h1,((in_region _ _ _ _ _).mp h2).1⟩
  · intro y hy
    obtain ⟨hz,hD'⟩ := (in_region _ _ _ _ _).mp hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (he y hD' hz)
    exact ⟨x,hx,hxy⟩

theorem stable_all {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    (hs : ∀ x, val (c q) (d q) m x = 0 → (W (c q) (d q) m).derivative.eval x ≠ 0) :
    ∀ᶠ t in 𝓝 q, (rootsR (c t) (d t) m).card = (rootsR (c q) (d q) m).card := by
  simpa [region] using stable hc hd m q Set.univ isClosed_univ
    (fun x _ h => ⟨hs x h, Filter.univ_mem⟩)

#print axioms stable
#print axioms stable_all
end CubicAppell.Census
