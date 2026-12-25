import Family
import Reflection
import Persistence

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology Sextic

def mirror (q : Source) : Source := (-q.1,q.2.1,-q.2.2.1,q.2.2.2)
def act (s : Bool) (q : Source) := if s then mirror q else q

theorem mirror_involutive (q : Source) : mirror (mirror q) = q := by simp [mirror]

theorem reflect_value (t x : ℂ) (q : Source) :
    (F t (mirror q).1 (mirror q).2.1 (mirror q).2.2.1 (mirror q).2.2.2).eval (-x) =
    (F t q.1 q.2.1 q.2.2.1 q.2.2.2).eval x := by
  simp [mirror,F]; ring

theorem mirror_sample (q : Source) : sample (mirror q) = sample q := by
  rw [sample_eq,sample_eq]
  rcases q with ⟨a,b,c,d⟩
  have e0 : r0 (-a) b (-c) d = r0 a b c d := by unfold r0; ring
  have e1 : r1 (-a) b (-c) d = r1 a b c d := by unfold r1; ring
  have e2 : r2 (-a) b (-c) d = r2 a b c d := by unfold r2; ring
  have e3 : r3 (-a) b (-c) d = r3 a b c d := by unfold r3; ring
  have e4 : r4 (-a) b (-c) d = r4 a b c d := by unfold r4; ring
  have e5 : r5 (-a) b (-c) d = r5 a b c d := by unfold r5; ring
  have e6 : r6 (-a) b (-c) d = r6 a b c d := by unfold r6; ring
  have e7 : r7 (-a) b (-c) d = r7 a b c d := by unfold r7; ring
  have e8 : r8 (-a) b (-c) d = r8 a b c d := by unfold r8; ring
  have e9 : r9 (-a) b (-c) d = r9 a b c d := by unfold r9; ring
  have e10 : r10 (-a) b (-c) d = r10 a b c d := by unfold r10; ring
  have e11 : r11 (-a) b (-c) d = r11 a b c d := by unfold r11; ring
  have e12 : r12 (-a) b (-c) d = r12 a b c d := by unfold r12; ring
  have e13 : r13 (-a) b (-c) d = r13 a b c d := by unfold r13; ring
  have e14 : r14 (-a) b (-c) d = r14 a b c d := by unfold r14; ring
  have e15 : r15 (-a) b (-c) d = r15 a b c d := by unfold r15; ring
  simp only [rho,mirror,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]

theorem act_sample (s : Bool) (q : Source) : sample (act s q) = sample q := by
  cases s
  · rfl
  · exact mirror_sample _

variable {b d : ℂ}

theorem nearby (b d : ℂ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in 𝓝 ((0,b,0,d) : Source), Matched e (times b d) (sample q).roots :=
  root_matching sample (fun q => (sample_shape q).1) (fun q => (sample_shape q).2)
    sample_cont (0,b,0,d) he

namespace Frame

variable (f : Frame b d)

theorem neighbourhood :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Metric.ball ((0,b,0,d) : Source) δ,
      f.Safe (sample q).roots := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearby b d (half_pos f.pos))
  exact ⟨δ,hδ,fun q hq => f.safe (h q hq)⟩

theorem ball_act (s : Bool) {q : Source} {δ : ℝ}
    (h : q ∈ Metric.ball ((0,b,0,d) : Source) δ) :
    act s q ∈ Metric.ball ((0,b,0,d) : Source) δ := by
  cases s
  · exact h
  · simpa [Metric.mem_ball,Prod.dist_eq,act,mirror] using h

end Frame
end Timing
