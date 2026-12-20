import Scale

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def Opp (c d : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  val c d n x = 0 → val c d (n+1) x * (W c d n).derivative.eval x < 0

theorem inter_step {c d x : ℝ} {n : ℕ} {S T : Finset ℝ}
    (h : Opp c d n x) (hs : x ∈ S ↔ val c d (n+1) x = 0)
    (ht : x ∈ T ↔ val c d n x = 0) :
    Jump (flag (val c d (n+1)) (val c d n)) x
      ((if x ∈ T then 1 else 0) - (if x ∈ S then 1 else 0)) := by
  simp only [hs,ht]
  apply flag_jump (val_deriv _ _ _ _) ((W c d n).hasDerivAt x) _ h
  intro hz
  have hn : val c d n x ≠ 0 := by
    intro he
    have hneg := h he
    simp [hz] at hneg
  rw [mul_assoc,← sq]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero hn)

theorem herm_rec (c : ℝ) (n : ℕ) (x : ℝ) :
    val c 0 (n+2) x = x*val c 0 (n+1) x + c*((n:ℝ)+1)*val c 0 n x := by
  unfold val
  cases n with
  | zero => simp [W,pow_two]
  | succ j =>
    rw [W.eq_4]
    simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
    ring

theorem herm_adj (c x : ℝ) (hc : c ≠ 0) (n : ℕ) :
    val c 0 (n+1) x = 0 → val c 0 n x ≠ 0 := by
  induction n with
  | zero => simp [val,W]
  | succ n ih =>
    intro hz hw
    rw [herm_rec,hw,mul_zero,zero_add] at hz
    exact mul_ne_zero (mul_ne_zero hc (by positivity)) (ih hw) hz

theorem herm_simple (c x : ℝ) (hc : c ≠ 0) (m : ℕ) (h : val c 0 m x = 0) :
    (W c 0 m).derivative.eval x ≠ 0 := by
  cases m with
  | zero => simp [val,W] at h
  | succ n =>
    rw [W_diff,eval_mul,eval_C]
    exact mul_ne_zero (by positivity) (herm_adj c x hc n h)

theorem herm_opp (n : ℕ) (x : ℝ) : Opp (-1) 0 n x := by
  intro h
  cases n with
  | zero => simp [val,W] at h
  | succ n =>
    have hne := herm_simple (-1) x (by norm_num) _ h
    rw [herm_rec,h,mul_zero,zero_add,W_diff,eval_mul,eval_C]
    rw [W_diff,eval_mul,eval_C] at hne
    unfold val
    rw [neg_one_mul,neg_mul,neg_mul,← sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hne)

theorem herm_neg (n : ℕ) : (rootsR (-1) 0 n).card = n := by
  induction n with
  | zero => simp [rootsR,W]
  | succ n ih =>
    let A := rootsR (-1) 0 (n+1)
    let B := rootsR (-1) 0 n
    obtain ⟨x,hx,h1,h2⟩ := ((flag_bot (-1) 0 n).and ((cut_bot A).and (cut_bot B))).exists
    obtain ⟨y,hy,h3,h4⟩ := ((flag_top (-1) 0 n).and ((cut_top A).and (cut_top B))).exists
    have e := balance isPreconnected_univ (A := A) (B := B)
      (fun u _ => inter_step (herm_opp n u) (in_roots _ _ _ _) (in_roots _ _ _ _))
      (Set.mem_univ x) (Set.mem_univ y)
    rw [hx,h1,h2,hy,h3,h4] at e
    change B.card = n at ih
    change A.card = _
    omega

#print axioms inter_step
#print axioms herm_simple
#print axioms herm_neg
end CubicAppell.Census
