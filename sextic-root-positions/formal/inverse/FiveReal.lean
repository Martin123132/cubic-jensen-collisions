import SourcePair
import RealShift
import Mathlib.Tactic.FinCases

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Sextic
set_option maxHeartbeats 5500000

/-- The bottleneck within the cluster is attained by its middle entry. -/
structure Five where
  z : Fin 5 → ℝ
  inc : StrictMono z
  inside : ∀ i, -3 < z i ∧ z i < 3
  root : ∀ i, cluster (z i) = 0
  mid : -28/100 < z 2 ∧ z 2 < -27/100
  upper : ∀ i, |z i + z (Fin.rev i)| ≤ -2 * z 2
  lower : ∀ i, -2 * z 2 ≤ |z 2 + z i|

theorem five_real : Nonempty Five := by
  let p : ℝ[X] := X^5 - 5*X^3 + 4*X + 1
  obtain ⟨a, h0, r0⟩ := rising p
    (a := -205/100) (b := -203/100) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have l0 := h0.1
  have u0 := h0.2
  obtain ⟨b, h1, r1⟩ := falling p
    (a := -80/100) (b := -78/100) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have l1 := h1.1
  have u1 := h1.2
  obtain ⟨c, h2, r2⟩ := rising p
    (a := -28/100) (b := -27/100) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have l2 := h2.1
  have u2 := h2.2
  obtain ⟨d, h3, r3⟩ := falling p
    (a := 114/100) (b := 116/100) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have l3 := h3.1
  have u3 := h3.2
  obtain ⟨e, h4, r4⟩ := rising p
    (a := 195/100) (b := 196/100) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have l4 := h4.1
  have u4 := h4.2
  have conv (x : ℝ) (hx : p.IsRoot x) : cluster x = 0 := by
    simpa [p, IsRoot.def, cluster] using hx
  refine ⟨⟨![a,b,c,d,e], ?_, ?_, ?_, h2, ?_, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num <;> linarith
  · intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  · intro i
    fin_cases i
    exact conv a r0
    exact conv b r1
    exact conv c r2
    exact conv d r3
    exact conv e r4
  · intro i
    rw [show ![a,b,c,d,e] 2 = c from rfl]
    fin_cases i <;> norm_num [Fin.rev,abs_le] <;> constructor <;> linarith
  · intro i
    rw [show ![a,b,c,d,e] 2 = c from rfl]
    fin_cases i <;> norm_num [le_abs] <;> first | (left; linarith) | (right; linarith)

namespace Five
variable (f : Five)

def gap : ℝ := -2 * f.z 2

theorem gap_range : 54/100 < f.gap ∧ f.gap < 56/100 := by
  unfold gap
  constructor <;> linarith [f.mid]

include f in
theorem real_pair {h : ℝ} (hp : 0 < h) (hs : h < 1/3) :
    SixReal (Q h) ∧ SixReal (Q (-h)) := by
  let L := fun (r : ℝ) (i : Fin 5) => -1/6 + r*f.z i
  have all (r : ℝ) (i : Fin 5) : (Q r).IsRoot (L r i) := by
    rw [IsRoot.def,show L r i = -1/6+r*f.z i from rfl, at_cluster,f.root,mul_zero]
  have pos : StrictMono (L h) :=
    fun _ _ e => add_lt_add_right (mul_lt_mul_of_pos_left (f.inc e) hp) _
  have neg : StrictAnti (L (-h)) :=
    fun _ _ e => add_lt_add_right (mul_lt_mul_of_neg_left (f.inc e) (by linarith)) _
  have last : L h 4 < 5/6 := by
    dsimp [L]
    linarith [mul_lt_mul_of_pos_left (f.inside 4).2 hp]
  have first : L (-h) 0 < 5/6 := by
    dsimp [L]
    linarith [mul_lt_mul_of_pos_left (f.inside 0).1 hp]
  exact ⟨⟨L h 0,L h 1,L h 2,L h 3,L h 4,5/6,pos (by decide),pos (by decide),
    pos (by decide),pos (by decide),last,all ..,all ..,all ..,all ..,all ..,fixed _⟩,
    ⟨L (-h) 4,L (-h) 3,L (-h) 2,L (-h) 1,L (-h) 0,5/6,neg (by decide),neg (by decide),
    neg (by decide),neg (by decide),first,all ..,all ..,all ..,all ..,all ..,fixed _⟩⟩

end Five
end Positions
