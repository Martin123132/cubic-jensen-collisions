import TimeRecord
import Pairing
import Slopes
import Mathlib.Tactic.FinCases

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000


structure Frame (b d : ℂ) where
  point : Fin 3 → Probe b d
  inj : Function.Injective (fun i => (point i).t)
  r : ℝ
  pos : 0 < r
  protects : ∀ i, Guard (point i).t r (times b d)

variable {b d : ℂ}

theorem three_discs (h0 : b ≠ 0 ∨ d ≠ 0) : Nonempty (Frame b d) := by
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := three_times h0
  obtain ⟨p,rfl⟩ := probe_at hu
  obtain ⟨q,rfl⟩ := probe_at hv
  obtain ⟨s,rfl⟩ := probe_at hw
  obtain ⟨x,hx,gx⟩ := exists_guard p.t (times b d)
  obtain ⟨y,hy,gy⟩ := exists_guard q.t (times b d)
  obtain ⟨z,hz,gz⟩ := exists_guard s.t (times b d)
  let f : Fin 3 → Probe b d := fun i => if i = 0 then p else if i = 1 then q else s
  refine ⟨⟨f,?_,min x (min y z),lt_min hx (lt_min hy hz),?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,uv,uw,vw,Ne.symm uv,Ne.symm uw,Ne.symm vw]
  · intro i
    fin_cases i
    · exact gx.shrink (min_le_left _ _)
    · exact gy.shrink ((min_le_right _ _).trans (min_le_left _ _))
    · exact gz.shrink ((min_le_right _ _).trans (min_le_right _ _))

namespace Frame

variable (f : Frame b d) {S T : Multiset ℂ}

theorem two (i : Fin 3) : (times b d).count (f.point i).t = 2 :=
  two_times (f.point i).good

theorem separated {i j : Fin 3} (ne : i ≠ j) :
    6*f.r ≤ dist (f.point i).t (f.point j).t := by
  apply f.protects j _ _ (f.inj.ne ne)
  apply Multiset.count_pos.mp
  rw [f.two]
  decide

theorem disjoint {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (Metric.ball (f.point i).t f.r) (Metric.ball (f.point j).t f.r) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Metric.mem_ball,dist_comm] at hi
  rw [Metric.mem_ball] at hj
  linarith [f.separated ne,f.pos,dist_triangle (f.point i).t x (f.point j).t]

def Safe (S : Multiset ℂ) := ∀ i, Secure (f.point i).t f.r S
def Labels (S : Multiset ℂ) (P : Fin 3 → Pair) := ∀ i, Fits (f.point i).t f.r S (P i)

theorem safe (h : Matched (f.r/2) (times b d) S) : f.Safe S :=
  fun i => (f.protects i).persistent f.pos (f.two i) h

theorem base : f.Safe (times b d) :=
  f.safe (Matched.self (by linarith [f.pos]) _)

theorem labels (h : f.Safe S) : ∃ P, f.Labels S P :=
  Classical.skolem.mp (fun i => (h i).labels)

theorem odd {i j : Fin 3} (ne : i ≠ j) : (f.point i).L ≠ (f.point j).L :=
  (f.point i).odd_separate (f.point j) (f.inj.ne ne)

theorem even : ∃ i j, (f.point i).M ≠ (f.point j).M := by
  rcases (f.point 0).even_separate (f.point 1) (f.point 2)
    (f.inj.ne (by decide)) (f.inj.ne (by decide)) (f.inj.ne (by decide)) with h|h
  · exact ⟨0,1,h⟩
  · exact ⟨0,2,h⟩

end Frame
end Timing
