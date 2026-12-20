import Signs

/- A linear raising operator gives real-rooted polynomial rows. The
   shifted derivative D+t supplies the exact finite recurrence. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Polynomial

def line (c d : ℝ) : ℂ[X] := C (c:ℂ)*X + C (d:ℂ)

def H (c d : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | m+1 => line c d * H c d m - (H c d m).derivative

theorem H_ne {c : ℝ} (hc : 0 < c) (d : ℝ) (m : ℕ) :
    ∀ a : ℂ, a.im ≠ 0 → (H c d m).eval a ≠ 0 := by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    intro a ha he
    have hs : Safe (H c d m) := fun z hz e => (ih z hz e).elim
    have h := (Safe.sign _ hs a ha).1
    rw [H,eval_sub,eval_mul] at he
    rw [← sub_eq_zero.mp he] at h
    have eq (u : ℂ) : S a u ((line c d).eval a*u) = c*a.im^2*(u.re^2+u.im^2) := by
      simp [S,line]; ring
    rw [eq] at h
    have hp := size_pos (ih a ha)
    exact (not_lt.mpr h) (by positivity)

theorem H_safe {c : ℝ} (hc : 0 < c) (d : ℝ) (m : ℕ) : Safe (H c d m) :=
  fun a ha e => (H_ne hc d m a ha e).elim

theorem H_der (c d : ℝ) (m : ℕ) :
    (H c d (m+1)).derivative = C (((m:ℂ)+1)*c) * H c d m := by
  induction m with
  | zero => simp [H,line]
  | succ m ih =>
    rw [H.eq_2 c d (m+1),map_sub,derivative_mul,ih]
    rw [H.eq_2 c d m]
    simp only [line,map_add,map_mul,derivative_mul,derivative_X,derivative_C,
      Nat.cast_add,Nat.cast_one,map_one,derivative_one]
    ring

def A (c d t : ℝ) : ℂ[X] := line c d + 2*C (t:ℂ)
def B (c d t : ℝ) (m : ℕ) : ℂ[X] :=
  -(C (t:ℂ)*line c d + C (t:ℂ)^2 + C ((m:ℂ)*c))

private theorem initial (c d t : ℝ) (m : ℕ) :
    step t (step t (H c d m)) = A c d t * step t (H c d m) + B c d t m * H c d m := by
  have h := H_der c d m
  rw [H.eq_2 c d m,map_sub,derivative_mul] at h
  have hl : (line c d).derivative = C (c:ℂ) := by simp [line]
  rw [hl] at h
  have hh : (H c d m).derivative.derivative = C (c:ℂ)*H c d m +
      line c d * (H c d m).derivative - C (((m:ℂ)+1)*c)*H c d m := by
    rw [← h]; ring
  simp only [step,map_add,derivative_mul,derivative_C,hh,A,B,map_mul,map_one]
  ring

private theorem step_mul (t : ℝ) (p b : ℂ[X]) :
    step t (p*b) = p.derivative*b + p*step t b := by
  simp only [step,derivative_mul]; ring

private theorem step_linear (t : ℝ) (u v w : ℂ[X]) :
    step t (u+v-w) = step t u + step t v - step t w := by
  simp only [step,map_add,map_sub]; ring

theorem finite_row (c d t : ℝ) (m j : ℕ) :
    row t (H c d m) (j+2) =
      A c d t * row t (H c d m) (j+1) +
      (B c d t m + C ((j:ℂ)*c)) * row t (H c d m) j -
      C ((j:ℂ)*t*c) * row t (H c d m) (j-1) := by
  induction j with
  | zero => simpa [row] using initial c d t m
  | succ j ih =>
    have ha : (A c d t).derivative = C (c:ℂ) := by simp [A,line,derivative_mul]
    have hb : (B c d t m).derivative = -(C (t:ℂ)*C (c:ℂ)) := by
      simp [B,line,derivative_mul,pow_two]
    conv_lhs => rw [row.eq_2 t _ (j+2),ih,step_linear,step_mul,step_mul,step_mul]
    simp only [ha,hb,derivative_C,map_add,← row.eq_2]
    cases j <;> simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,map_zero,map_one,map_add,map_mul] <;> ring

#print axioms H_ne
#print axioms finite_row
end CubicAppell.Edge
