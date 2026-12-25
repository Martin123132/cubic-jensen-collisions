import Loss

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- A coupling lists matched entries with multiplicity. It does not identify equal times. -/
def Matched (e : ℝ) (S T : Multiset ℂ) : Prop :=
  ∃ W : Multiset (ℂ × ℂ), W.map Prod.fst = S ∧ W.map Prod.snd = T ∧
    ∀ z ∈ W, dist z.1 z.2 ≤ e

def disc (a : ℂ) (r : ℝ) (S : Multiset ℂ) :=
  S.filter (fun x => dist x a < r)

def Guard (a : ℂ) (r : ℝ) (S : Multiset ℂ) : Prop :=
  ∀ x ∈ S, x ≠ a → 6*r ≤ dist x a

structure Secure (a : ℂ) (r : ℝ) (S : Multiset ℂ) : Prop where
  two : (disc a r S).card = 2
  gap : ∀ x ∈ S, dist x a < r ∨ 4*r ≤ dist x a

variable {a c : ℂ} {r s e : ℝ} {S T W : Multiset ℂ}

theorem Matched.self (hr : 0 ≤ r) (S : Multiset ℂ) : Matched r S S := by
  refine ⟨S.map (fun z => (z,z)), ?_, ?_, ?_⟩
  · simp [Multiset.map_map]
  · simp [Multiset.map_map]
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
    simpa using hr

/-- Restrict a matching to a submultiset where both tests always agree. -/
theorem Matched.restrict (h : Matched e S T) (P Q : ℂ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (agree : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ e → (P x ↔ Q y)) :
    Matched e (S.filter P) (T.filter Q) := by
  obtain ⟨m,rfl,rfl,hm⟩ := h
  have he : m.filter (P ∘ Prod.fst) = m.filter (Q ∘ Prod.snd) := by
    apply Multiset.filter_congr
    intro z hz
    exact agree _ (Multiset.mem_map.mpr ⟨z,hz,rfl⟩) _
      (Multiset.mem_map.mpr ⟨z,hz,rfl⟩) (hm z hz)
  refine ⟨m.filter (P ∘ Prod.fst),?_,?_,fun z hz => hm z (Multiset.mem_filter.mp hz).1⟩
  · rw [Multiset.filter_map]
  · rw [he,Multiset.filter_map]

theorem Matched.card (h : Matched e S T) : S.card = T.card := by
  obtain ⟨m,rfl,rfl,_⟩ := h
  simp

theorem exists_guard (a : ℂ) (S : Multiset ℂ) : ∃ r : ℝ, 0 < r ∧ Guard a r S := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp [Guard]⟩
  | cons x S ih =>
    obtain ⟨s,hs,g⟩ := ih
    by_cases h : x = a
    · subst x
      refine ⟨s,hs,?_⟩
      intro y hy ne
      exact g y ((Multiset.mem_cons.mp hy).resolve_left ne) ne
    refine ⟨min s (dist x a / 6),lt_min hs (by have := dist_pos.mpr h; linarith),?_⟩
    intro y hy ne
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · linarith [min_le_right s (dist y a / 6)]
    · linarith [min_le_left s (dist x a / 6),g y hy ne]

theorem Guard.shrink (g : Guard a r S) (le : s ≤ r) : Guard a s S :=
  fun x hx ne => le_trans (by linarith : 6*s ≤ 6*r) (g x hx ne)

theorem Guard.persistent (g : Guard a r S) (hr : 0 < r) (ha : S.count a = 2)
    (h : Matched (r/2) S T) : Secure a r T := by
  constructor
  · have he := h.restrict (fun x => x = a) (fun y => dist y a < r) (by
      intro x hx y _ dxy
      constructor
      · rintro rfl; rw [dist_comm]; linarith
      · intro dy
        by_contra ne
        linarith [dist_triangle x y a, g x hx ne])
    have cnt := he.card.symm
    rw [Multiset.filter_eq',ha,Multiset.card_replicate] at cnt
    exact cnt
  · obtain ⟨m,rfl,rfl,hm⟩ := h
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    have hv := hm z hz
    by_cases h : z.1 = a
    · left; rw [dist_comm,← h]; linarith
    right
    have hg := g z.1 (Multiset.mem_map.mpr ⟨z,hz,rfl⟩) h
    linarith [dist_triangle z.1 z.2 a]

theorem Secure.part (hs : Secure a r S) (ht : Secure a r T)
    (h : Matched e S T) (he : e < 2*r) : Matched e (disc a r S) (disc a r T) := by
  apply h.restrict
  intro x hx y hy hxy
  have hr : 0 < r := by linarith [show 0 ≤ dist x y from dist_nonneg]
  constructor
  · intro h1
    exact (ht.gap y hy).resolve_right (by
      rw [dist_comm] at hxy; linarith [dist_triangle y x a])
  · intro h1
    exact (hs.gap x hx).resolve_right (by linarith [dist_triangle x y a])

end Timing
