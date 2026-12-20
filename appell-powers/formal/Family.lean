import Switch

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- Twice the quadratic coefficient and twelve times the cubic coefficient. -/
def W (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 + C c
  | j+3 => X * W c d (j+2) + C (c*(j+2))*W c d (j+1) +
      C (d*(((j:ℝ)+2)*(j+1)/4))*W c d j

abbrev val (c d : ℝ) (m : ℕ) (x : ℝ) := (W c d m).eval x

theorem W_heat (q : ℝ) (n : ℕ) : W (2*q) 1 n = P q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [W,P]
    | j+3 =>
      rw [W.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega),one_mul]

theorem W_diff (c d : ℝ) (n : ℕ) :
    (W c d (n+1)).derivative = C ((n:ℝ)+1)*W c d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [W,pow_two,map_ofNat,derivative_mul] <;> ring
    | j+3 =>
      rw [W.eq_4 c d (j+1)]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [W.eq_4 c d j]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,
        map_ofNat,div_eq_mul_inv]
      ring

theorem val_deriv (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (val c d (n+1)) (((n:ℝ)+1)*val c d n x) x := by
  simpa only [W_diff,eval_mul,eval_C] using (W c d (n+1)).hasDerivAt x

theorem W_ne (c d : ℝ) (m : ℕ) : W c d m ≠ 0 := by
  induction m with
  | zero => simp [W]
  | succ n ih =>
    intro h
    have ht := W_diff c d n
    rw [h,map_zero] at ht
    have hc : C ((n:ℝ)+1) ≠ 0 := C_ne_zero.mpr (by positivity)
    exact mul_ne_zero hc ih ht.symm

def rootsR (c d : ℝ) (n : ℕ) := (W c d n).roots.toFinset

@[simp] theorem in_roots (c d : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ rootsR c d n ↔ val c d n x = 0 := by
  rw [rootsR,Multiset.mem_toFinset,mem_roots (W_ne _ _ _)]
  rfl

theorem val_cont {E : Type*} [TopologicalSpace E] {c d x : E → ℝ}
    (hc : Continuous c) (hd : Continuous d) (hx : Continuous x) (m : ℕ) :
    Continuous (fun p => val (c p) (d p) m (x p)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp only [val,W,eval_add,eval_pow,eval_X,eval_C,eval_one]; fun_prop
    | j+3 =>
      have h2 := ih (j+2) (by omega)
      have h1 := ih (j+1) (by omega)
      have h0 := ih j (by omega)
      simp only [val,W.eq_4,eval_add,eval_mul,eval_X,eval_C]
      fun_prop

#print axioms W_heat
#print axioms W_diff
#print axioms in_roots
#print axioms val_cont
end CubicAppell.Census
