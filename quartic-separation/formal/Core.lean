import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Martin Ollett | Cubic Appell duality | private formalization by OpenAI Codex.
   Algebraic statements about recurrence-defined polynomials and formal jets. -/
set_option autoImplicit false
namespace CubicAppell

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def P (q : K) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 + C (2*q)
  | n+3 => X * P q (n+2) + C (2*q*(n+2)) * P q (n+1) +
      C (((n:K)+2)*(n+1)/4) * P q n

theorem consecutive (q a : K) (n : ℕ) :
    (P q (n+1)).eval a = 0 → (P q (n+2)).eval a = 0 → (P q n).eval a ≠ 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    intro h₁ h₂ h₀
    rw [P, eval_add, eval_add, eval_mul, eval_mul, eval_mul, h₀, h₁, eval_C, eval_C] at h₂
    have hp := ih h₀ h₁
    have h : ((n:K)+2)*(n+1)/4 * (P q n).eval a ≠ 0 := by
      have u : (n:K)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
      have v : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_ne_zero (div_ne_zero (mul_ne_zero u v) (by norm_num)) hp
    simp only [mul_zero, add_zero, zero_add] at h₂
    exact h h₂

private theorem threeStep {R : ℕ → Prop} (h0 : R 0) (h1 : R 1) (h2 : R 2)
    (step : ∀ n, R n → R (n+1) → R (n+2) → R (n+3)) (n : ℕ) : R n := by
  suffices R n ∧ R (n+1) ∧ R (n+2) from this.1
  induction n with
  | zero => exact ⟨h0,h1,h2⟩
  | succ n h => exact ⟨h.2.1,h.2.2,step n h.1 h.2.1 h.2.2⟩

theorem appell (q : K) (n : ℕ) :
    derivative (P q (n+1)) = C ((n:K)+1) * P q n := by
  induction n using threeStep with
  | h0 => simp [P]
  | h1 => simp [P, pow_two]; ring
  | h2 => simp [P, pow_two, map_ofNat]; ring
  | step n h0 h1 h2 =>
    rw [P.eq_4 q (n+1)]
    simp only [map_add, derivative_mul, derivative_C, derivative_X,
      h0, h1, h2, zero_mul, zero_add, one_mul]
    rw [P.eq_4 q n]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul, map_one, map_ofNat, div_eq_mul_inv]
    ring

theorem noTriple (q a : K) (n : ℕ) (h : (P q (n+2)).eval a = 0)
    (h' : (derivative (P q (n+2))).eval a = 0) :
    (derivative (derivative (P q (n+2)))).eval a ≠ 0 := by
  have u : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have v : ((n+1:ℕ):K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [appell, eval_mul, eval_C] at h'
  have k := consecutive q a n ((mul_eq_zero.mp h').resolve_left v) h
  rw [appell, derivative_mul, derivative_C, zero_mul, zero_add, appell, eval_mul,
    eval_C, eval_mul, eval_C]
  exact mul_ne_zero v (mul_ne_zero u k)

/-- Formal jet at a point of a solution of f'' = 8q f' - 4z f. -/
def jet (q a u v : K) : ℕ → K
  | 0 => u
  | 1 => v
  | 2 => 8*q*v - 4*a*u
  | n+3 => 8*q*jet q a u v (n+2) - 4*a*jet q a u v (n+1)
    - 4*(n+1)*jet q a u v n

def W (f g : ℕ → K) (n : ℕ) := f n * g (n+1) - g n * f (n+1)
def gap (f g : ℕ → K) (n : ℕ) := f n * g (n+2) - g n * f (n+2)

section Pair
variable (q a u v s t : K)
local notation "f" => jet q a u v
local notation "g" => jet q a s t

omit [CharZero K] in
theorem gapStep (n : ℕ) :
    gap f g (n+1) = 8*q*W f g (n+1) + 4*(n+1)*W f g n := by
  unfold gap W
  rw [jet.eq_4 q a u v n, jet.eq_4 q a s t n]
  ring

omit [CharZero K] in
theorem wStep (n : ℕ) :
    W f g (n+2) = 4*a*W f g (n+1) + 4*(n+1)*gap f g n := by
  unfold gap W
  rw [jet.eq_4 q a u v n, jet.eq_4 q a s t n]
  ring

theorem determinant (n : ℕ) :
    W f g n = 4^n * (P q n).eval a * (u*t - s*v) := by
  induction n using threeStep with
  | h0 => simp [W, jet, P]
  | h1 => simp [W, jet, P]; ring
  | h2 => simp [W, jet, P]; ring
  | step n h0 h1 h2 =>
    rw [wStep, gapStep, h0, h1, h2, P.eq_4 q n]
    simp only [eval_add, eval_mul, eval_C, eval_X, pow_succ]
    push_cast
    ring

end Pair

private theorem contact (q a : K) (n : ℕ) (h : (P q (n+2)).eval a = 0)
    (h' : (P q (n+1)).eval a = 0) (u v s t : K) (ind : u*t-s*v ≠ 0) :
    jet q a u v (n+2) = 0 := by
  let f := jet q a u v
  let g := jet q a s t
  have h₃ : (P q (n+3)).eval a ≠ 0 := fun hz => consecutive q a (n+1) h hz h'
  have hW : W f g (n+3) ≠ 0 := by
    rw [determinant]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h₃) ind
  have rel : f (n+2) * W f g (n+3) =
      f (n+3) * gap f g (n+2) - f (n+4) * W f g (n+2) := by
    unfold gap W
    ring
  rw [gapStep, determinant q a u v s t (n+2), determinant q a u v s t (n+1), h, h'] at rel
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at rel
  exact (mul_eq_zero.mp rel).resolve_right hW

/-- A multiple zero is exactly a point where every formal solution jet vanishes
    at the indicated order. No analytic existence or zero-location theorem is used. -/
theorem double_iff (q a : K) (n : ℕ) :
    ((P q (n+2)).eval a = 0 ∧ (derivative (P q (n+2))).eval a = 0) ↔
      ∀ u v : K, jet q a u v (n+2) = 0 := by
  rw [appell, eval_mul, eval_C]
  have hp : ((n+1:ℕ):K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [mul_eq_zero, or_iff_right hp]
  constructor
  · rintro ⟨h,h'⟩ u v
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · subst u
        subst v
        have z (m : ℕ) : jet q a 0 0 m = 0 := by
          induction m using threeStep with
          | h0 => rfl
          | h1 => rfl
          | h2 => simp [jet]
          | step m k0 k1 k2 =>
            rw [jet.eq_4 q a 0 0 m, k0, k1, k2]
            simp
        exact z _
      · exact contact q a n h h' u v 1 0 (by simp [hv])
    · exact contact q a n h h' u v 0 1 (by simp [hu])
  · intro h
    have vanish (k : ℕ) (hz : W (jet q a 1 0) (jet q a 0 1) k = 0) :
        (P q k).eval a = 0 := by
      rw [determinant] at hz
      simp only [zero_mul, sub_zero, mul_one] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
    constructor
    · apply vanish
      unfold W
      rw [h 1 0, h 0 1]
      ring
    · apply vanish
      unfold W
      rw [h 1 0, h 0 1]
      ring

#check double_iff
#print axioms consecutive
#print axioms appell
#print axioms noTriple
#print axioms determinant
#print axioms double_iff
end CubicAppell
