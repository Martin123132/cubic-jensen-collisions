import Persist

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem boxes {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (F t) (G t x) x)
    (q : ℝ) (S : Finset ℝ) (D : Set ℝ)
    (h : ∀ x ∈ S, F q x = 0 ∧ G q x ≠ 0 ∧ D ∈ 𝓝 x) :
    ∃ V : ℝ → Set ℝ, (∀ x ∈ S, x ∈ V x ∧ IsOpen (V x) ∧ V x ⊆ D) ∧
      (S : Set ℝ).PairwiseDisjoint V ∧
      ∀ᶠ t in 𝓝 q, ∀ x ∈ S, ∃! y, y ∈ V x ∧ F t y = 0 := by
  obtain ⟨U,hu,hsep⟩ := S.finite_toSet.t2_separation
  have hex : ∀ x ∈ S, ∃ V : Set ℝ, x ∈ V ∧ IsOpen V ∧ V ⊆ (D ∩ U x) ∧
      ∀ᶠ t in 𝓝 q, ∃! y, y ∈ V ∧ F t y = 0 := by
    intro x hx
    obtain ⟨hz,hn,hi⟩ := h x hx
    exact persist hc hg hd hz hn (inter_mem hi ((hu x).2.mem_nhds (hu x).1))
  choose! V hv using hex
  refine ⟨V,fun x hx => ⟨(hv x hx).1,(hv x hx).2.1,fun _ hy => ((hv x hx).2.2.1 hy).1⟩,
    ?_,(eventually_all_finset S).mpr fun x hx => (hv x hx).2.2.2⟩
  intro x hx y hy hne
  exact (hsep hx hy hne).mono (fun _ hz => ((hv x hx).2.2.1 hz).2)
    (fun _ hz => ((hv y hy).2.2.1 hz).2)

theorem boxes_card {S T : Finset ℝ} {V : ℝ → Set ℝ}
    (hd : (S : Set ℝ).PairwiseDisjoint V)
    (hu : ∀ x ∈ S, ∃! y, y ∈ V x ∧ y ∈ T)
    (hc : ∀ y ∈ T, ∃ x ∈ S, y ∈ V x) : S.card = T.card := by
  choose u hu' huniq using fun x hx => (hu x hx : ∃ y, (y ∈ V x ∧ y ∈ T) ∧
    ∀ z, (z ∈ V x ∧ z ∈ T) → z = y)
  apply Finset.card_bij u
  · exact fun x hx => (hu' x hx).2
  · intro x hx y hy he
    apply hd.elim hx hy
    exact Set.not_disjoint_iff.mpr ⟨u x hx,(hu' x hx).1,he.symm ▸ (hu' y hy).1⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hc y hy
    exact ⟨x,hx,(huniq x hx y ⟨hxy,hy⟩).symm⟩

#print axioms boxes
#print axioms boxes_card
end CubicAppell.Census
