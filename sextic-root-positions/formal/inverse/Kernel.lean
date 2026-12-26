import Initial
import FinalRows
noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
open S4

/-- Paper eleven leaves at most the b direction at a pure fifth coordinate. -/
theorem kernel10 {x v : Source} (hn : NonEven x) (h : Blind 10 x v) :
    v = 0 ∨ (Pure x ∧ v = (0,v.2.1,0,0)) := by
  have nz : (invariant x).1 ≠ 0 ∨ (invariant x).2.1 ≠ 0 ∨
      (invariant x).2.2.1 ≠ 0 ∨ (invariant x).2.2.2.2 ≠ 0 := by
    rcases hn with h|h
    · exact .inl (pow_ne_zero 2 h)
    · exact .inr (.inr (.inl (pow_ne_zero 2 h)))
  have rel : (invariant x).2.2.2.1 ^ 2 = (invariant x).1*(invariant x).2.2.1 :=
    mul_pow _ _ _
  obtain ⟨hz,hq,hv,hw,hu⟩ := rankSix nz rel (tangent_rel x v)
    ((slope3 x v).symm.trans (h 3 (by decide)))
    ((slope4 x v).symm.trans (h 4 (by decide)))
    ((slope5 x v).symm.trans (h 5 (by decide)))
    ((slope6 x v).symm.trans (h 6 (by decide)))
    ((slope7 x v).symm.trans (h 7 (by decide)))
    ((slope8 x v).symm.trans (h 8 (by decide)))
    ((slope9 x v).symm.trans (h 9 (by decide)))
    ((slope10 x v).symm.trans (h 10 (by decide)))
  obtain ⟨ha,hc⟩ := odd_pivot hn hz hq hv
  rcases hu with hu|⟨hA,hb,_,hd,hC⟩
  · left
    exact Prod.ext ha (Prod.ext hu (Prod.ext hc hw))
  right
  have hx : x.1 = 0 := eq_zero_of_pow_eq_zero (n := 2) hA
  have cn : x.2.2.1 ≠ 0 := fun z => hC (by simp [invariant,z])
  exact ⟨⟨hx,hb,hd,cn⟩,Prod.ext ha (Prod.ext rfl (Prod.ext hc hw))⟩

end Rank
end Timing
