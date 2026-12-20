import Jumps

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

abbrev cold (n : ℕ) (x : ℝ) := (P (0:ℝ) n).eval x

def Triple (a b c : ℝ) : Prop :=
  (0 ≤ b*c → c ≠ 0 → a*c < 0) ∧ (c = 0 → a*b < 0)

theorem shift {a b c x k : ℝ} (h : Triple a b c) (hx : x < 0) (hk : 0 < k) :
    Triple b c (x*c + k*a) := by
  by_cases hc : c = 0
  · have hba : k*(a*b) < 0 := mul_neg_of_pos_of_neg hk (h.2 hc)
    have hd : b*(x*c + k*a) < 0 := by rw [hc]; nlinarith
    exact ⟨fun _ _ => hd,fun he => (right_ne_zero_of_mul hd.ne he).elim⟩
  have hn : 0 ≤ c*(x*c + k*a) → b*c < 0 := by
    intro ht
    by_contra! he
    have hneg := mul_neg_of_pos_of_neg hk (h.1 he hc)
    have hneg' := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hc)
    linarith only [ht,hneg,hneg']
  constructor
  · intro hcd hd
    have hp : 0 < c*(x*c+k*a) := lt_of_le_of_ne hcd (mul_ne_zero hc hd).symm
    have hmul := mul_neg_of_neg_of_pos (hn hcd) hp
    apply lt_of_mul_lt_mul_right _ (sq_nonneg c)
    rw [zero_mul]
    convert hmul using 1
    ring
  · intro hd
    apply hn
    simp [hd]

theorem cold_triple (n : ℕ) {x : ℝ} (hx : x < 0) :
    Triple (cold n x) (cold (n+1) x) (cold (n+2) x) := by
  induction n with
  | zero =>
    have h := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hx.ne)
    simp [cold,P,Triple,h.not_ge, hx.ne]
  | succ n ih =>
    have h := shift ih hx (by positivity : 0 < ((n:ℝ)+2)*(n+1)/4)
    change Triple _ _ ((P (0:ℝ) (n+3)).eval x)
    rw [P.eq_4]
    simpa only [eval_add,eval_mul,eval_X,eval_C,mul_zero,zero_mul,add_zero] using h

theorem cold_sturm (n : ℕ) {x : ℝ} (hx : x < 0) (hz : cold (n+1) x = 0) :
    cold (n+2) x * cold n x < 0 := by
  have h := cold_triple n hx
  have hn : cold (n+2) x ≠ 0 := by
    intro he
    have h1 := h.2 he
    simp [hz] at h1
  rw [mul_comm]
  exact h.1 (by simp [hz]) hn

#print axioms cold_sturm
end CubicAppell.Census
