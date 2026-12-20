import PowerPoly

/- Formal coefficient identification for general cubic weight.
   Generalizes the A3 proof without modifying its sources. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census.Gen
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

def phase (q k z : K) : PowerSeries K :=
  C z * X + C q * X^2 + C (k/3 : K) * X^3

def generating (q k z : K) : PowerSeries K := (exp K).subst (phase q k z)

omit [CharZero K] in
private theorem nilPhase (q k z : K) : constantCoeff (phase q k z) = 0 := by
  simp [phase]

theorem start (q k z : K) : coeff 0 (generating q k z) = 1 := by
  have h := HasSubst.of_constantCoeff_zero' (nilPhase q k z)
  rw [generating, coeff_subst' h, finsum_eq_single _ 0]
  · simp
  · intro j hj
    rw [coeff_zero_eq_constantCoeff, map_pow, nilPhase, zero_pow hj, smul_zero]

theorem genODE (q k z : K) : derivative K (generating q k z) =
    C z * generating q k z + C (2*q) * (X * generating q k z) +
    C (k : K) * (X^2 * generating q k z) := by
  have hd : derivative K (phase q k z) =
      C z + C (2*q) * X + C (k : K) * X^2 := by
    have h : C (k : K) = 3 * C (k/3 : K) := by
      conv_lhs => rw [show (k:K) = 3*(k/3:K) by ring, map_mul, map_ofNat]
    rw [h]
    simp only [phase, map_add, Derivation.leibniz, derivative_C, derivative_X,
      derivative_pow, smul_eq_mul, map_mul, map_ofNat]
    norm_num
    ring
  unfold generating
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (nilPhase q k z)), derivative_exp, hd]
  ring

private theorem coeffStep (q k z : K) (n : ℕ) :
    coeff (n+1) (generating q k z) * ((n:K)+1) =
    z * coeff n (generating q k z) +
    2*q * (if 1 ≤ n then coeff (n-1) (generating q k z) else 0) +
    (k:K) * (if 2 ≤ n then coeff (n-2) (generating q k z) else 0) := by
  rw [← coeff_derivative, genODE]
  have e := coeff_X_pow_mul' (generating q k z) 1 n
  rw [pow_one] at e
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', e]

/-- The exponential coefficient formula of the manuscript in every degree. -/
theorem exponential_eq (q k z : K) (n : ℕ) :
    (n.factorial : K) * coeff n (generating q k z) = (Q q k n).eval z := by
  have h1 : coeff 1 (generating q k z) = z := by
    simpa [start] using coeffStep q k z 0
  have h2 : coeff 2 (generating q k z) * 2 = z*z + 2*q := by
    simpa [start, h1, one_add_one_eq_two] using coeffStep q k z 1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Q, start]
    | 1 => simp [Q, h1]
    | 2 => simpa [Q, Nat.factorial, pow_two, mul_comm] using h2
    | n+3 =>
      have h := coeffStep q k z (n+2)
      simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat,
        show 1 ≤ n+2 by omega, show 2 ≤ n+2 by omega, ite_true] at h
      rw [Q.eq_4 q k n, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C, ← ih (n+2) (by omega),
        ← ih (n+1) (by omega), ← ih n (by omega)]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linear_combination ((n:K)+2)*((n:K)+1)*n.factorial * h


theorem power_coeff (m : ℕ) (l t z : ℂ) :
    (m.factorial : ℂ) * coeff m ((exp ℂ).subst (C z * X + C (-t/(2*m)) * X^2 +
      C (-t*l/(3*m^2))*X^3)) = (power m l t).eval z := by
  rw [power,← exponential_eq,generating,phase,show -t*l/(m:ℂ)^2/3 = -t*l/(3*m^2) by ring]

#print axioms exponential_eq
#print axioms power_coeff
end CubicAppell.Census.Gen
