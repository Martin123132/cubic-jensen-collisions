import Three
import Mathlib.Data.Fintype.Pigeonhole

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000


def reflect (s : Bool) (p : Pair) : Pair := if s then p.swap else p

theorem reflected (s : Bool) (p : Pair) :
    centre (reflect s p) = centre p ∧ gap (reflect s p) = orient s (gap p) ∧
    bag (reflect s p) = bag p := by
  cases s
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨by simp [reflect,centre,add_comm],by simp [reflect,gap,orient]; ring,
      by simpa only [reflect,ite_true,bag,Prod.fst_swap,Prod.snd_swap] using
        Multiset.pair_comm p.2 p.1⟩

namespace Frame

variable {b d : ℂ} (f : Frame b d) {S T : Multiset ℂ} {e : ℝ}
  {P Q : Fin 3 → Pair}

/-- The even pair can be chosen once before seeing either matching.
The same swap is applied to all three labels, not just to the two selected gaps. -/
theorem consistent_reflection (hs : f.Safe S) (ht : f.Safe T)
    (hp : f.Labels S P) (hq : f.Labels T Q) (h : Matched e S T) :
    ∃ (s : Bool) (i j : Fin 3), i ≠ j ∧ (f.point i).L ≠ (f.point j).L ∧
      f.Labels T (fun u => reflect s (Q u)) ∧
      (∀ u, dist (centre (P u)) (centre (reflect s (Q u))) ≤ e) ∧
      dist (gap (P i)) (gap (reflect s (Q i))) ≤ e ∧
      dist (gap (P j)) (gap (reflect s (Q j))) ≤ e := by
  have h₁ := fun u => matched_gap (hs u) (ht u) (hp u) (hq u) h
  choose sign works using fun u => (h₁ u).2
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt sign (by decide)
  refine ⟨sign i,i,j,ne,f.odd ne,?_,?_,?_,?_⟩
  · intro u
    unfold Fits
    rw [(reflected _ _).2.2]
    exact hq u
  · intro u
    rw [(reflected _ _).1]
    exact (h₁ u).1
  · rw [(reflected _ _).2.1]; exact works i
  · rw [(reflected _ _).2.1,eq]; exact works j

end Frame
end Timing
