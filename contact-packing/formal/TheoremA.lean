import PackCount
import PackException

/- Martin Ollett, Contact Packing, Theorem A. Private Lean verification
   with mathematical and computational contributions from OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

theorem full_iff [IsAlgClosed F] {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q : F) :
    (sites (poly q n)).card = n/2 ↔ n = 5 ∧ ringChar F = 53 ∧ q^3 = -1 := by
  have h := (packing hn hv q).1
  constructor
  · intro he
    have hn5 : n = 5 := by omega
    subst n
    exact ⟨rfl,only53 hv (by omega)⟩
  · rintro ⟨rfl,hc,hq⟩
    have := two53 hc hq
    omega

/-- Geometric counts, using Mathlib multiplicity rather than a count of rational points.
    F can be the algebraic closure of the base field; q is unrestricted in F. -/
theorem theoremA [IsAlgClosed F] (n : ℕ) (hn : 4 ≤ n)
    (hv : ringChar F = 0 ∨ n < ringChar F) (q : F) :
    let S := {x : F | (poly q n).rootMultiplicity x = 2}
    S.Finite ∧
    8*S.ncard ≤ 3*n+2 ∧
    (q = 0 → 8*S.ncard ≤ 3*n) ∧
    (S.ncard = n/2 ↔ n = 5 ∧ ringChar F = 53 ∧ q^3 = -1) := by
  obtain ⟨hf,he⟩ := counted hn hv q
  obtain ⟨hb,hz⟩ := packing hn hv q
  unfold doubles at he
  refine ⟨hf,?_,?_,?_⟩
  · rwa [he]
  · rwa [he]
  · rw [he]; exact full_iff hn hv q

/-- Direct specialization to the unchanged polynomial in the A8 formalization. -/
theorem complex_A (n : ℕ) (hn : 4 ≤ n) (q : ℂ) :
    let S := {x : ℂ | (CubicAppell.P q n).rootMultiplicity x = 2}
    S.Finite ∧ 8*S.ncard ≤ 3*n+2 ∧ (q = 0 → 8*S.ncard ≤ 3*n) ∧ S.ncard < n/2 := by
  have h0 : ringChar ℂ = 0 := by simp
  have h := theoremA n hn (Or.inl h0) q
  rw [bridge] at h
  obtain ⟨hf,hb,hz,he⟩ := h
  rw [h0] at he
  exact ⟨hf,hb,hz,by omega⟩

#check theoremA
#print axioms bridge
#print axioms double
#print axioms fifth
#print axioms second_count
#print axioms only53
#print axioms two53
#print axioms full_iff
#print axioms theoremA
#print axioms complex_A

end Packing
