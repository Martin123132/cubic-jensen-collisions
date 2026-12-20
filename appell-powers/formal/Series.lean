import Core
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Exp

/- Martin Ollett | private formalization of the exponential bridge by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

def phase (q z : K) : PowerSeries K :=
  C z * X + C q * X^2 + C (1/12 : K) * X^3

def generating (q z : K) : PowerSeries K := (exp K).subst (phase q z)

omit [CharZero K] in
private theorem nilPhase (q z : K) : constantCoeff (phase q z) = 0 := by
  simp [phase]

theorem start (q z : K) : coeff 0 (generating q z) = 1 := by
  have h := HasSubst.of_constantCoeff_zero' (nilPhase q z)
  rw [generating, coeff_subst' h, finsum_eq_single _ 0]
  · simp
  · intro j hj
    rw [coeff_zero_eq_constantCoeff, map_pow, nilPhase, zero_pow hj, smul_zero]

theorem genODE (q z : K) : derivative K (generating q z) =
    C z * generating q z + C (2*q) * (X * generating q z) +
    C (1/4 : K) * (X^2 * generating q z) := by
  have hd : derivative K (phase q z) =
      C z + C (2*q) * X + C (1/4 : K) * X^2 := by
    have h : C (1/4 : K) = 3 * C (1/12 : K) := by
      rw [show (1/4:K) = 3*(1/12:K) by ring, map_mul, map_ofNat]
    rw [h]
    simp only [phase, map_add, Derivation.leibniz, derivative_C, derivative_X,
      derivative_pow, smul_eq_mul, map_mul, map_ofNat]
    norm_num
    ring
  unfold generating
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (nilPhase q z)), derivative_exp, hd]
  ring

private theorem coeffStep (q z : K) (n : ℕ) :
    coeff (n+1) (generating q z) * ((n:K)+1) =
    z * coeff n (generating q z) +
    2*q * (if 1 ≤ n then coeff (n-1) (generating q z) else 0) +
    (1/4:K) * (if 2 ≤ n then coeff (n-2) (generating q z) else 0) := by
  rw [← coeff_derivative, genODE]
  have e := coeff_X_pow_mul' (generating q z) 1 n
  rw [pow_one] at e
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', e]

/-- The exponential coefficient formula of the manuscript in every degree. -/
theorem exponential_eq (q z : K) (n : ℕ) :
    (n.factorial : K) * coeff n (generating q z) = (P q n).eval z := by
  have h1 : coeff 1 (generating q z) = z := by
    simpa [start] using coeffStep q z 0
  have h2 : coeff 2 (generating q z) * 2 = z*z + 2*q := by
    simpa [start, h1, one_add_one_eq_two] using coeffStep q z 1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [P, start]
    | 1 => simp [P, h1]
    | 2 => simpa [P, Nat.factorial, pow_two, mul_comm] using h2
    | n+3 =>
      have h := coeffStep q z (n+2)
      simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat,
        show 1 ≤ n+2 by omega, show 2 ≤ n+2 by omega, ite_true] at h
      rw [P.eq_4 q n, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C, ← ih (n+2) (by omega),
        ← ih (n+1) (by omega), ← ih n (by omega)]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linear_combination ((n:K)+2)*((n:K)+1)*n.factorial * h

#print axioms exponential_eq
end CubicAppell
