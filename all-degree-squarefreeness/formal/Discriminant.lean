import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

section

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
end
section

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
end
end
section

/- Martin Ollett | private formalization of the derivative bridge by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell

/-- Entire solutions in the manuscript's normalization. -/
def Solves (q : ℂ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ z, deriv (deriv f) z / 4 - 2*q*deriv f z + z*f z = 0

variable {q : ℂ} {f : ℂ → ℂ}

private theorem stepDeriv (hf : Differentiable ℂ f) (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f z) z := by
  have h : Differentiable ℂ (iteratedDeriv n f) := by
    induction n with
    | zero => simpa using hf
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  rw [iteratedDeriv_succ]
  exact (h z).hasDerivAt

theorem Solves.derived (h : Solves q f) (n : ℕ) :
    iteratedDeriv (n+2) f = fun z =>
      8*q*iteratedDeriv (n+1) f z - 4*z*iteratedDeriv n f z -
      4*(n:ℂ)*iteratedDeriv (n-1) f z := by
  induction n with
  | zero =>
    funext z
    change iteratedDeriv (1+1) f z = 8*q*iteratedDeriv 1 f z - 4*z*iteratedDeriv 0 f z -
      4*((0:ℕ):ℂ)*iteratedDeriv 0 f z
    rw [iteratedDeriv_succ (n:=1), iteratedDeriv_one, iteratedDeriv_zero]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    have eq := h.2 z
    linear_combination 4 * eq
  | succ n ih =>
    funext z
    have d := (((stepDeriv h.1 (n+1) z).const_mul (8*q)).sub
      (((hasDerivAt_id' z).const_mul 4).mul (stepDeriv h.1 n z))).sub
      ((stepDeriv h.1 (n-1) z).const_mul (4*(n:ℂ)))
    conv_lhs => rw [iteratedDeriv_succ (n:=n+2), ih]
    refine d.deriv.trans ?_
    cases n <;> simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_zero, Nat.cast_one] <;> ring

private theorem induct3 {R : ℕ → Prop} (h0 : R 0) (h1 : R 1) (h2 : R 2)
    (step : ∀ n, R n → R (n+1) → R (n+2) → R (n+3)) (n : ℕ) : R n := by
  suffices R n ∧ R (n+1) ∧ R (n+2) from this.1
  induction n with
  | zero => exact ⟨h0,h1,h2⟩
  | succ n h => exact ⟨h.2.1,h.2.2,step n h.1 h.2.1 h.2.2⟩

theorem Solves.jet_eq (h : Solves q f) (a : ℂ) (n : ℕ) :
    iteratedDeriv n f a = jet q a (f a) (deriv f a) n := by
  induction n using induct3 with
  | h0 => simp [jet]
  | h1 => simp [jet]
  | h2 => rw [h.derived 0]; simp [jet]
  | step n h0 h1 h2 =>
    rw [h.derived (n+1), jet.eq_4]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, h0, h1, h2]

theorem Solves.contact_deriv (h : Solves q f) {a : ℂ} {n : ℕ}
    (ha : (P q (n+2)).eval a = 0)
    (hb : (Polynomial.derivative (P q (n+2))).eval a = 0) :
    iteratedDeriv (n+2) f a = 0 := by
  rw [h.jet_eq]
  exact (double_iff q a n).mp ⟨ha,hb⟩ _ _

theorem single_jet_warning :
    jet (0:ℂ) 1 0 1 2 = 0 ∧ (P (0:ℂ) 2).eval 1 = 1 := by
  simp [jet, P]

#print axioms Solves.jet_eq
#print axioms Solves.contact_deriv
#print axioms single_jet_warning
end CubicAppell
end
end
section

/- Martin Ollett | private construction of entire solutions by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Construction

abbrev Row := ℂ × ℂ × ℂ
def rhs (q a : ℂ) (r : Row) : ℂ := 8*q*r.2.1 - 4*a*r.1 - 4*r.2.2

/-- The n-th coefficients at a of f, f', (z-a)f. -/
def row (q a u v : ℂ) : ℕ → Row
  | 0 => (u, v, 0)
  | n+1 =>
    let r := row q a u v n
    (r.2.1 / ↑(n+1), rhs q a r / ↑(n+1), r.1)

def major (q a : ℂ) (T : ℝ) : ℝ := ‖8*q‖ + ‖4*a‖ + ‖(4:ℂ)‖*T

def Bounded (r : Row) (n : ℕ) (T M : ℝ) : Prop :=
  ‖r.1‖ * T^n ≤ M ∧ ‖r.2.1‖ * T^n ≤ M ∧ ‖r.2.2‖ * T^n ≤ M*T

private theorem rhs_bound {r : Row} {n : ℕ} {T M : ℝ} (q a : ℂ)
    (ht : 0 ≤ T) (h : Bounded r n T M) :
    ‖rhs q a r‖ * T^n ≤ M * major q a T := by
  obtain ⟨hu,hv,hw⟩ := h
  calc
    _ ≤ (‖8*q*r.2.1 - 4*a*r.1‖ + ‖4*r.2.2‖) * T^n :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg ht n)
    _ ≤ (‖8*q*r.2.1‖ + ‖4*a*r.1‖ + ‖4*r.2.2‖) * T^n :=
      mul_le_mul_of_nonneg_right (add_le_add_left (norm_sub_le _ _) _) (pow_nonneg ht n)
    _ = ‖8*q‖ * (‖r.2.1‖*T^n) + ‖4*a‖ * (‖r.1‖*T^n) +
        ‖(4:ℂ)‖ * (‖r.2.2‖*T^n) := by simp only [norm_mul]; ring
    _ ≤ ‖8*q‖ * M + ‖4*a‖ * M + ‖(4:ℂ)‖ * (M*T) := by gcongr
    _ = M * major q a T := by unfold major; ring

private theorem divide_step (x : ℂ) (n : ℕ) {T M D : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M) (hx : ‖x‖*T^n ≤ M*D) (hn : D*T ≤ ↑(n+1)) :
    ‖x / ↑(n+1)‖ * T^(n+1) ≤ M := by
  rw [norm_div, Complex.norm_natCast, pow_succ, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = ‖x‖ * T^n * T := by ring
    _ ≤ M*D*T := mul_le_mul_of_nonneg_right hx ht
    _ ≤ M*↑(n+1) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hm

private theorem scaled (q a u v : ℂ) (T : ℝ) (ht : 1 ≤ T) :
    ∃ N : ℕ, ∃ M : ℝ, ∀ n ≥ N, Bounded (row q a u v n) n T M := by
  have ht0 : 0 ≤ T := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max T (major q a T * T))
  let r := row q a u v N
  let M := (‖r.1‖ + ‖r.2.1‖ + ‖r.2.2‖)*T^N
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨N,M,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    change Bounded r N T M
    refine ⟨?_,?_,le_trans ?_ (le_mul_of_one_le_right hm ht)⟩ <;>
      unfold M <;> apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht0 N) <;>
      linarith [norm_nonneg r.1, norm_nonneg r.2.1, norm_nonneg r.2.2]
  | succ n hn ih =>
    have hn' : max T (major q a T*T) ≤ ((n+1:ℕ):ℝ) :=
      le_trans hN.le (by exact_mod_cast Nat.le_succ_of_le hn)
    obtain ⟨hu,hv⟩ := max_le_iff.mp hn'
    rw [row]
    refine ⟨divide_step _ n ht0 hm (D:=1) ?_ ?_,
      divide_step _ n ht0 hm (rhs_bound q a ht0 ih) hv, ?_⟩
    · simpa using ih.2.1
    · simpa using hu
    · rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih.1 ht0

def EntireCoeffs (c : ℕ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → Summable (fun n => ‖c n‖ * R^n)

private theorem geometric {c : ℕ → ℂ} {T R M : ℝ} {N : ℕ} (hr : 0 < R)
    (ht : 2*R ≤ T) (h : ∀ n ≥ N, ‖c n‖ * T^n ≤ M) :
    Summable (fun n => ‖c n‖ * R^n) := by
  have ht0 : 0 < T := by linarith
  have hg := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
  apply Summable.of_norm_bounded_eventually hg
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖c n‖ * (T*(1/2))^n := by gcongr; linarith
    _ = ‖c n‖ * T^n * (1/2:ℝ)^n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h n hn) (by positivity)

theorem converges (q a u v : ℂ) :
    EntireCoeffs (fun n => (row q a u v n).1) ∧
    EntireCoeffs (fun n => (row q a u v n).2.1) ∧
    EntireCoeffs (fun n => (row q a u v n).2.2) ∧
    EntireCoeffs (fun n => rhs q a (row q a u v n)) := by
  have all (R : ℝ) (hr : 0 < R) := scaled q a u v (max (2*R) 1) (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro R hr <;> obtain ⟨N,M,h⟩ := all R hr
  · exact geometric (N:=N) (M:=M) hr (le_max_left _ 1) fun n hn => (h n hn).1
  · exact geometric (N:=N) (M:=M) hr (le_max_left _ 1) fun n hn => (h n hn).2.1
  · exact geometric (N:=N) (M:=M*max (2*R) 1) hr (le_max_left _ 1) fun n hn => (h n hn).2.2
  · exact geometric (N:=N) (M:=M*major q a (max (2*R) 1)) hr (le_max_left _ 1)
      fun n hn => rhs_bound q a (by positivity) (h n hn)

#print axioms converges
end CubicAppell.Construction
end
end
section

/- Martin Ollett | private formalization by OpenAI Codex.
   The sum is centered at the requested point, not necessarily at zero. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
namespace Construction

def series (a : ℂ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * (z-a)^n

variable {c d : ℕ → ℂ}

private theorem EntireCoeffs.sum_at (hc : EntireCoeffs c) (a z : ℂ) :
    Summable (fun n => c n * (z-a)^n) := by
  apply Summable.of_norm_bounded (hc (‖z-a‖+1) (by positivity))
  intro n
  rw [norm_mul, norm_pow]
  gcongr
  linarith

private theorem split (hc : EntireCoeffs c) (a z : ℂ) :
    series a c z = c 0 + ∑' n : ℕ, c (n+1) * (z-a)^(n+1) := by
  simpa only [series, pow_zero, mul_one] using (hc.sum_at a z).tsum_eq_zero_add

private theorem center (hc : EntireCoeffs c) (a : ℂ) :
    series a c a = c 0 := by simp [split hc]

theorem termwise (hc : EntireCoeffs c) (hd : EntireCoeffs d)
    (h : ∀ n, c (n+1) = d n / ↑(n+1)) (a z : ℂ) :
    HasDerivAt (series a c) (series a d z) z := by
  let R := ‖z-a‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hz : z ∈ Metric.ball a R := by
    rw [Metric.mem_ball, dist_eq_norm]
    unfold R
    linarith
  let g (n : ℕ) (y : ℂ) := c (n+1) * (y-a)^(n+1)
  let g' (n : ℕ) (y : ℂ) := d n * (y-a)^n
  have hterm (n : ℕ) (y : ℂ) : HasDerivAt (g n) (g' n y) y := by
    have aux := ((((hasDerivAt_id' y).sub_const a).pow (n+1)).const_mul (c (n+1)))
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have k : c (n+1) * (((n+1:ℕ):ℂ) * (y-a)^(n+1-1) * 1) = g' n y := by
      rw [h, mul_one, ← mul_assoc, div_mul_cancel₀ _ hn, Nat.add_sub_cancel]
    rw [← k]
    exact aux
  have hbound (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball a R) :
      ‖g' n y‖ ≤ ‖d n‖ * R^n := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    unfold g'
    rw [norm_mul, norm_pow]
    gcongr
  have hsum : Summable (fun n => g n a) := by
    simp [g]
  have hder := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=g') (hd R hR)
    Metric.isOpen_ball (convex_ball a R).isPreconnected (fun n y _ => hterm n y)
    hbound (Metric.mem_ball_self hR) hsum hz
  rw [show series a c = (fun y => c 0 + ∑' n, g n y) from funext (split hc a)]
  exact hder.const_add (c 0)

private theorem shift (hd : EntireCoeffs d)
    (h0 : d 0 = 0) (h : ∀ n, d (n+1) = c n) (a z : ℂ) :
    series a d z = series a c z * (z-a) := by
  rw [split hd, h0, zero_add]
  simp only [h, pow_succ, ← mul_assoc, tsum_mul_right, series]

end Construction

open Construction

theorem entire_pair (q a u v : ℂ) :
    ∃ f : ℂ → ℂ, Solves q f ∧ f a = u ∧ deriv f a = v := by
  let A n := (row q a u v n).1
  let B n := (row q a u v n).2.1
  let H n := (row q a u v n).2.2
  let D n := rhs q a (row q a u v n)
  obtain ⟨ha,hb,hh,hd⟩ : EntireCoeffs A ∧ EntireCoeffs B ∧ EntireCoeffs H ∧ EntireCoeffs D :=
    converges q a u v
  have p (z : ℂ) := termwise ha hb (fun n => by simp [A,B,row]) a z
  have r (z : ℂ) := termwise hb hd (fun n => by simp [B,D,row]) a z
  have hp : deriv (series a A) = series a B := funext fun z => (p z).deriv
  refine ⟨series a A, ⟨fun z => (p z).differentiableAt, ?_⟩, ?_, ?_⟩
  · intro z
    rw [hp, (r z).deriv]
    have hs : series a H z = series a A z * (z-a) :=
      shift hh (by simp [H,row]) (fun n => by simp [H,A,row]) a z
    have ht : series a D z = 8*q*series a B z - 4*a*series a A z - 4*series a H z := by
      have comb := (((hb.sum_at a z).hasSum.mul_left (8*q)).sub
        ((ha.sum_at a z).hasSum.mul_left (4*a))).sub ((hh.sum_at a z).hasSum.mul_left 4)
      have eq : (fun n => D n * (z-a)^n) =
          (fun n => 8*q*(B n * (z-a)^n) - 4*a*(A n * (z-a)^n) - 4*(H n * (z-a)^n)) := by
        funext n
        simp only [D,rhs,A,B,H,sub_mul,mul_assoc]
      unfold series
      rw [eq]
      exact comb.tsum_eq
    rw [ht, hs]
    ring
  · rw [center ha]; rfl
  · rw [hp, center hb]; rfl

/-- For the converse, the two initial values are independently attainable. -/
theorem entire_iff (q a : ℂ) (n : ℕ) :
    ((P q (n+2)).eval a = 0 ∧ (Polynomial.derivative (P q (n+2))).eval a = 0) ↔
      ∀ f : ℂ → ℂ, Solves q f → iteratedDeriv (n+2) f a = 0 := by
  constructor
  · rintro ⟨ha,hb⟩ f hf
    exact hf.contact_deriv ha hb
  · intro h
    apply (double_iff q a n).mpr
    intro u v
    obtain ⟨f, hf, hu, hv⟩ := entire_pair q a u v
    have hz := h f hf
    rw [hf.jet_eq,hu,hv] at hz
    exact hz

#print axioms entire_pair
#print axioms entire_iff
end CubicAppell
end
end
section

/- Martin Ollett | private proof by OpenAI Codex. The main theorem relates
   actual coefficients and ordinary complex derivatives on both sides. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell

/-- m! [w^m] exp(zw + qw^2 + w^3/12). -/
def cubic (q : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (m.factorial : ℂ) * PowerSeries.coeff m (generating q z)

theorem cubic_as_eval (q : ℂ) (m : ℕ) :
    cubic q m = fun z => (P q m).eval z :=
  funext fun z => exponential_eq q z m

theorem cubic_deriv (q : ℂ) (m : ℕ) :
    deriv (cubic q m) = fun z => (Polynomial.derivative (P q m)).eval z := by
  rw [cubic_as_eval]
  exact funext fun z => ((P q m).hasDerivAt z).deriv

/-- Formal-exponential polynomial against actual entire solutions, for arbitrary
    complex q and a. No assumption of solvability or analyticity beyond the
    differentiability and equation in Solves. -/
theorem cubic_double_iff (q a : ℂ) (n : ℕ) :
    (cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0) ↔
      ∀ f : ℂ → ℂ, Solves q f → iteratedDeriv (n+2) f a = 0 := by
  rw [cubic_deriv, cubic_as_eval]
  exact entire_iff q a n

theorem cubic_second_ne {q a : ℂ} {n : ℕ}
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    deriv (deriv (cubic q (n+2))) a ≠ 0 := by
  rw [cubic_as_eval] at hz
  rw [cubic_deriv] at hd
  rw [cubic_deriv, ((Polynomial.derivative (P q (n+2))).hasDerivAt a).deriv]
  exact noTriple q a n hz hd

/-- A single vanishing derivative does not characterize a multiple root. -/
theorem one_solution_is_not_enough :
    cubic 0 2 1 = 1 ∧ ∃ f : ℂ → ℂ, Solves 0 f ∧ f 1 = 0 ∧
      deriv f 1 = 1 ∧ iteratedDeriv 2 f 1 = 0 := by
  obtain ⟨f,h,u,v⟩ := entire_pair 0 1 0 1
  refine ⟨?_,f,h,u,v,?_⟩
  · rw [cubic_as_eval]
    exact single_jet_warning.2
  · rw [h.jet_eq,u,v]
    exact single_jet_warning.1

/-- Pointwise determinant identity for ordinary complex derivatives. -/
theorem cubic_wronskian {q : ℂ} {f g : ℂ → ℂ} (hf : Solves q f) (hg : Solves q g)
    (a : ℂ) (m : ℕ) :
    iteratedDeriv m f a * iteratedDeriv (m+1) g a -
    iteratedDeriv m g a * iteratedDeriv (m+1) f a =
      4^m * cubic q m a * (f a * deriv g a - g a * deriv f a) := by
  rw [hf.jet_eq, hg.jet_eq, hg.jet_eq, hf.jet_eq, cubic_as_eval]
  exact determinant q a (f a) (deriv f a) (g a) (deriv g a) m

/-- Two solutions suffice provided their initial data are independent at a. -/
theorem two_solutions {q a : ℂ} {f g : ℂ → ℂ} (hf : Solves q f) (hg : Solves q g)
    (hi : f a * deriv g a - g a * deriv f a ≠ 0) (n : ℕ) :
    (cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0) ↔
     (iteratedDeriv (n+2) f a = 0 ∧ iteratedDeriv (n+2) g a = 0) := by
  constructor
  · intro h
    have hv := (cubic_double_iff q a n).mp h
    exact ⟨hv f hf, hv g hg⟩
  · rintro ⟨hu,hv⟩
    have k (m : ℕ) (hz : 4^m * cubic q m a * (f a * deriv g a - g a * deriv f a) = 0) :
        cubic q m a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)).resolve_left
        (pow_ne_zero _ (by norm_num))
    have hprev : cubic q (n+1) a = 0 := by
      apply k
      rw [← cubic_wronskian hf hg, hu, hv]
      ring
    constructor
    · apply k
      rw [← cubic_wronskian hf hg, hu, hv]
      ring
    · simp only [cubic_as_eval] at hprev
      simp only [cubic_deriv, appell, Polynomial.eval_mul, hprev, mul_zero]

#print axioms cubic_wronskian
#print axioms two_solutions
#check cubic_double_iff
#check cubic_second_ne
#check one_solution_is_not_enough
#print axioms cubic_double_iff
#print axioms cubic_second_ne
#print axioms one_solution_is_not_enough
end CubicAppell
end
end
section

/- Bivariate lift. The inner variable is heat, the outer is location. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Event
open Polynomial

def F : ℕ → (ℂ[X])[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2+C (2*X)
  | n+3 => X * F (n+2) + C (C (2*((n:ℂ)+2))*X)*F (n+1) +
      C (C (((n:ℂ)+2)*(n+1)/4))*F n

theorem specialize (q : ℂ) (m : ℕ) :
    (F m).map (evalRingHom q) = P q m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [F,P]
    | 1 => simp [F,P]
    | 2 => simp [F,P]
    | j+3 =>
      rw [F.eq_4, P.eq_4]
      simp only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,coe_evalRingHom,
        eval_mul,eval_C,eval_X,ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
      rw [mul_right_comm (2:ℂ) _ q]

private theorem lower {R : Type*} [CommRing R] [Nontrivial R] {p b : R[X]} {n : ℕ}
    (hp : p.Monic ∧ p.natDegree = n) (hb : b.natDegree < n) :
    (p+b).Monic ∧ (p+b).natDegree = n := by
  have h : b.natDegree < p.natDegree := hp.2.symm ▸ hb
  exact ⟨hp.1.add_of_left (degree_lt_degree (by exact h)),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hp.2⟩

theorem shape (m : ℕ) : (F m).Monic ∧ (F m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [F]
    | 1 => simp [F]
    | 2 =>
      rw [F.eq_3]
      exact lower ⟨monic_X_pow _,by simp⟩ (by rw [natDegree_C]; decide)
    | j+3 =>
      obtain ⟨h2,d2⟩ := ih (j+2) (by omega)
      have d1 := (ih (j+1) (by omega)).2
      have d0 := (ih j (by omega)).2
      rw [F.eq_4]
      apply lower
      · apply lower
        · exact ⟨monic_X.mul h2,by rw [monic_X.natDegree_mul h2,natDegree_X,d2]; omega⟩
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)

theorem shape_P (q : ℂ) (m : ℕ) : (P q m).Monic ∧ (P q m).natDegree = m := by
  rw [← specialize]
  exact ⟨(shape m).1.map _,((shape m).1.natDegree_map _).trans (shape m).2⟩

theorem spec_eval (q a : ℂ) (m : ℕ) :
    ((F m).eval (C a)).eval q = (P q m).eval a := by
  rw [← specialize,eval_map]
  have h := eval₂_at_apply (p := F m) (evalRingHom q) (C a)
  simpa using h.symm

theorem heat (q a : ℂ) (m : ℕ) :
    ((F m).eval (C a)).derivative.eval q = (P q m).derivative.derivative.eval a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [F,P]
    | 1 => simp [F,P]
    | 2 => simp [F,P,pow_two,derivative_mul]; ring
    | j+3 =>
      rw [F.eq_4,P.eq_4]
      simp only [eval_add,eval_mul,eval_C,eval_X,map_add,derivative_mul,derivative_C,
        derivative_X,zero_mul,zero_add,mul_one,one_mul,ih j (by omega),
        ih (j+1) (by omega),ih (j+2) (by omega),spec_eval]
      rw [appell q (j+1)]
      simp only [eval_mul,eval_C,Nat.cast_add,Nat.cast_one]
      ring

#print axioms shape
#print axioms specialize
#print axioms heat
end CubicAppell.Event
end
end
section

/- First-order evaluation. No assumption about analytic branches of roots. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Event
open Polynomial
abbrev E := DualNumber ℂ

def pair (r d : ℂ) : E := (r,d)
@[simp] theorem val_pair (r d : ℂ) : (pair r d).fst = r := rfl
@[simp] theorem vel_pair (r d : ℂ) : (pair r d).snd = d := rfl

def base : E →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

def atHeat (q : ℂ) : ℂ[X] →+* E where
  toFun p := pair (p.eval q) (p.derivative.eval q)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p r := by apply TrivSqZeroExt.ext <;> simp
  map_mul' p r := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp [derivative_mul,add_comm]

theorem base_pair (a d : ℂ) : base (pair a d) = a := rfl

def liftP (q : ℂ) (m : ℕ) : E[X] := (F m).map (atHeat q)

theorem lift_shape (q : ℂ) (m : ℕ) :
    (liftP q m).Monic ∧ (liftP q m).natDegree = m :=
  ⟨(shape m).1.map _,((shape m).1.natDegree_map _).trans (shape m).2⟩

theorem reduction (q : ℂ) (m : ℕ) : (liftP q m).map base = P q m := by
  unfold liftP
  rw [Polynomial.map_map]
  exact specialize q m

private theorem shift (p : E[X]) (a d : ℂ) :
    p.eval (pair a d) =
      pair (base (p.eval (pair a 0))) ((p.eval (pair a 0)).snd +
      ((p.map base).derivative.eval a)*d) := by
  have h : (pair 0 d)^2 = 0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]; simp
  have e : (pair a d) = (pair a 0) + (pair 0 d) := by
    apply TrivSqZeroExt.ext <;> simp
  have hd : (p.map base).derivative.eval a = base (p.derivative.eval (pair a 0)) := by
    rw [derivative_map,eval_map]
    exact eval₂_at_apply base (pair a 0)
  rw [e,eval_add_of_sq_eq_zero _ _ _ h,hd]
  apply TrivSqZeroExt.ext
  · simp; rfl
  · rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul]
    simp; exact Or.inl rfl

theorem eval_lift (q a d : ℂ) (m : ℕ) :
    (liftP q m).eval (pair a d) =
      pair ((P q m).eval a) ((P q m).derivative.derivative.eval a +
        (P q m).derivative.eval a * d) := by
  have h : (liftP q m).eval (pair a 0) = atHeat q ((F m).eval (C a)) := by
    unfold liftP
    have e : (pair a 0) = atHeat q (C a) := by
      change _ = pair ((C a).eval q) ((C a).derivative.eval q)
      simp
    rw [e,eval_map,eval₂_at_apply]
  rw [shift,h,reduction]
  change pair (((F m).eval (C a)).eval q) (((F m).eval (C a)).derivative.eval q +
    (P q m).derivative.eval a*d) = _
  rw [spec_eval,heat]

#print axioms reduction
#print axioms eval_lift
end CubicAppell.Event
end
end
section

/- Martin Ollett | A5 | private proof by OpenAI Codex.
   Eight times the manuscript boundary expression, in the original polynomial. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology

def gauge (q : ℝ) : ℝ := -8*q/3
def weight (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := 8*m+4+4*c^3-8*c*x

def R (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C 2*p*p.derivative.derivative - p.derivative*p.derivative -
  C (2*c)*p*p.derivative + (C 4*X-C (2*c^2))*p*p

def energy (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp (-2*c*x) * (R c p).eval x

theorem ode (q x : ℝ) (m : ℕ) :
    (P q m).derivative.derivative.derivative.eval x =
      4*m*(P q m).eval x - 4*x*(P q m).derivative.eval x -
      8*q*(P q m).derivative.derivative.eval x := by
  match m with
  | 0 => simp [P]
  | 1 => simp [P]
  | 2 => simp [P,pow_two,derivative_mul]; ring
  | j+3 =>
    simp only [appell,derivative_mul,derivative_C,zero_mul,zero_add]
    rw [P.eq_4 q j]
    simp only [eval_add,eval_mul,eval_X,eval_C,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

theorem identity (q x : ℝ) (m : ℕ) :
    (R (gauge q) (P q m)).derivative.eval x -
      2*gauge q*(R (gauge q) (P q m)).eval x =
      weight (gauge q) m x * ((P q m).eval x)^2 := by
  simp only [R,map_sub,map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
    mul_one,eval_zero,eval_add,eval_sub,eval_mul,eval_X,eval_C,ode,weight,gauge]
  ring

theorem energy_deriv (q : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (energy (gauge q) (P q m))
      (weight (gauge q) m x * (Real.exp (-2*gauge q*x)*((P q m).eval x)^2)) x := by
  have h := (((hasDerivAt_id' x).const_mul (-2*gauge q)).exp).mul
    ((R (gauge q) (P q m)).hasDerivAt x)
  rw [mul_left_comm (weight _ _ _), ← identity q x m]
  have e (w d r : ℝ) : w * (d - 2*gauge q*r) = w * (-2*gauge q*1)*r + w*d := by ring
  rw [e]
  exact h

theorem at_root {p : ℝ[X]} {x : ℝ} (c : ℝ) (hz : p.eval x = 0) :
    energy c p x = -Real.exp (-2*c*x) * (p.derivative.eval x)^2 := by
  simp only [energy,R,eval_add,eval_sub,eval_mul,hz]
  ring

/-- One scaled limit covers both ends. The variable t always tends to +infinity. -/
theorem end_limit {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    Tendsto (fun t : ℝ => energy c p (t/(2*c))) atTop (𝓝 0) := by
  have h := ((R c p).comp (C ((2*c)⁻¹)*X)).tendsto_div_exp_atTop
  have e (t : ℝ) : -2*c*(t/(2*c)) = -t := by field_simp
  refine h.congr (fun t => ?_)
  simp only [energy,e,eval_comp,eval_mul,eval_C,eval_X,Real.exp_neg]
  simp only [div_eq_mul_inv]
  rw [mul_comm (2*c)⁻¹ t, mul_comm]

#print axioms ode
#print axioms energy_deriv
#print axioms end_limit
end CubicAppell.Boundary
end
end
section

/- Strictness across isolated derivative zeros; one-sided tail tests. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology Set

theorem rise {p : ℝ[X]} (hp : p ≠ 0) {f w : ℝ → ℝ} {u v : ℝ}
    (hd : ∀ x, HasDerivAt f (w x * (p.eval x)^2) x)
    (huv : u < v) (hw : ∀ x ∈ Ioo u v, 0 < w x) : f u < f v := by
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v) hf.continuous.continuousOn
      hf.differentiableOn
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonneg (hw x hx).le (sq_nonneg _)
  by_contra! he
  apply hp
  apply p.eq_zero_of_infinite_isRoot
  apply (Ioo_infinite huv).mono
  intro x hx
  have flat : f =ᶠ[𝓝 x] fun _ => f u := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy' := Ioo_subset_Icc_self hy
    exact le_antisymm ((hm hy' (right_mem_Icc.mpr huv.le) hy.2.le).trans he)
      (hm (left_mem_Icc.mpr huv.le) hy' hy.1.le)
  have hz : w x * (p.eval x)^2 = 0 := (hd x).unique
    ((hasDerivAt_const x (f u)).congr_of_eventuallyEq flat)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hw x hx).ne')

theorem fall {p : ℝ[X]} (hp : p ≠ 0) {f w : ℝ → ℝ} {u v : ℝ}
    (hd : ∀ x, HasDerivAt f (w x * (p.eval x)^2) x)
    (huv : u < v) (hw : ∀ x ∈ Ioo u v, w x < 0) : f v < f u := by
  have hn (x : ℝ) : HasDerivAt (fun z => -f z) (-w x * (p.eval x)^2) x := by
    rw [neg_mul]
    exact (hd x).neg
  have h := rise hp (f := fun z => -f z) (w := fun z => -w z) hn huv
    (fun x hx => neg_pos.mpr (hw x hx))
  exact neg_lt_neg_iff.mp h

theorem right_tail {c b : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hl : Tendsto (fun t => f (t/(2*c))) atTop (𝓝 0))
    (hd : ∀ u v, b ≤ u → u < v → f v < f u) : 0 < f b := by
  have h : 0 ≤ f (b+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop ((b+1)*(2*c))] with t ht
    exact (hd (b+1) _ (by linarith) ((lt_div_iff₀ (by positivity : 0 < 2*c)).mpr ht)).le
  exact h.trans_lt (hd _ _ le_rfl (by linarith))

theorem left_tail {c a : ℝ} {f : ℝ → ℝ} (hc : c < 0)
    (hl : Tendsto (fun t => f (t/(2*c))) atTop (𝓝 0))
    (hd : ∀ u v, v ≤ a → u < v → f v < f u) : f a < 0 := by
  have h : f (a-1) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop ((a-1)*(2*c))] with t ht
    exact (hd _ (a-1) (by linarith) ((div_lt_iff_of_neg (by linarith : 2*c < 0)).mpr ht)).le
  exact (hd _ _ le_rfl (by linarith : a-1 < a)).trans_le h

#print axioms rise
#print axioms right_tail
#print axioms left_tail
end CubicAppell.Boundary
end
end
section

/- Boundary positivity past a double root, for all three signs of heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology Set

private theorem increasing_weight {c : ℝ} (hc : c < 0) (m : ℕ) {x y : ℝ} (h : x < y) :
    weight c m x < weight c m y := by
  unfold weight
  linarith only [mul_lt_mul_of_neg_left h hc]

private theorem decreasing_weight {c : ℝ} (hc : 0 < c) (m : ℕ) {x y : ℝ} (h : x < y) :
    weight c m y < weight c m x := by
  unfold weight
  linarith only [mul_lt_mul_of_pos_left h hc]

theorem past_zero {q a b : ℝ} {m : ℕ} (hp : P q m ≠ 0)
    (ha : energy (gauge q) (P q m) a = 0) (hab : a < b) :
    0 < energy (gauge q) (P q m) b := by
  let c := gauge q
  let p := P q m
  let f := energy c p
  let w := fun x => weight c m x * Real.exp (-2*c*x)
  have hd (x : ℝ) : HasDerivAt f (w x * (p.eval x)^2) x := by
    unfold w
    rw [mul_assoc]
    exact energy_deriv q m x
  have up (h : ∀ x ∈ Ioo a b, 0 < weight c m x) : 0 < f b := by
    have ht := rise (p := p) hp (f := f) (w := w) hd hab
      (fun x hx => mul_pos (h x hx) (Real.exp_pos _))
    exact lt_of_eq_of_lt ha.symm ht
  have down {u v : ℝ} (huv : u < v) (h : ∀ x ∈ Ioo u v, weight c m x < 0) :
      f v < f u :=
    fall (p := p) hp (f := f) (w := w) hd huv
      (fun x hx => mul_neg_of_neg_of_pos (h x hx) (Real.exp_pos _))
  rcases lt_trichotomy c 0 with hc | hc | hc
  · by_cases hw : 0 ≤ weight c m a
    · exact up (fun _ hx => hw.trans_lt (increasing_weight hc m hx.1))
    have hneg : f a < 0 := by
      apply left_tail (f := f) hc (end_limit hc.ne p)
      intro u v hv huv
      exact down huv (fun _ hx =>
        (increasing_weight hc m (hx.2.trans_le hv)).trans (lt_of_not_ge hw))
    exact (hneg.ne ha).elim
  · apply up
    intro x _
    rw [hc]
    simp only [weight,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero]
    positivity
  · by_cases hw : 0 ≤ weight c m b
    · exact up (fun _ hx => hw.trans_lt (decreasing_weight hc m hx.2))
    apply right_tail (f := f) hc (end_limit hc.ne' p)
    intro u v hu huv
    exact down huv (fun _ hx =>
      (decreasing_weight hc m (hu.trans_lt hx.1)).trans (lt_of_not_ge hw))

theorem no_root_right {q a : ℝ} {n : ℕ}
    (hz : (P q (n+2)).eval a = 0)
    (hd : (P q (n+2)).derivative.eval a = 0) {b : ℝ} (hab : a < b) :
    (P q (n+2)).eval b ≠ 0 := by
  have hp : P q (n+2) ≠ 0 := by
    intro he
    have h := noTriple q a n hz hd
    simp [he] at h
  have ha : energy (gauge q) (P q (n+2)) a = 0 := by rw [at_root _ hz,hd]; ring
  intro hb
  have hn := past_zero hp ha hab
  rw [at_root _ hb] at hn
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.exp_pos _).le) (sq_nonneg _))) hn

#print axioms past_zero
#print axioms no_root_right
end CubicAppell.Boundary
end
end
section

/- Martin Ollett | A4 | private formalization by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Polynomial

def S (a u v : ℂ) : ℝ := a.im * (u.re*v.im - u.im*v.re)

theorem size_pos {u : ℂ} (hu : u ≠ 0) : 0 < u.re^2 + u.im^2 := by
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h => hu (Complex.ext hr h)
    positivity
  · positivity

theorem scaled (a c u v : ℂ) (h : S a u v ≤ 0) : S a (c*u) (c*v) ≤ 0 := by
  have he : S a (c*u) (c*v) = (c.re^2 + c.im^2)*S a u v := by
    simp [S]; ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

def Safe (p : ℂ[X]) : Prop := ∀ a : ℂ, a.im ≠ 0 → p.eval a = 0 → p = 0

theorem Safe.sign (p : ℂ[X]) (hp : Safe p) (a : ℂ) (ha : a.im ≠ 0) :
    S a (p.eval a) (p.derivative.eval a) ≤ 0 ∧
    (S a (p.eval a) (p.derivative.eval a) = 0 → p.natDegree = 0) := by
  by_cases hd : p.natDegree = 0
  · refine ⟨?_, fun _ => hd⟩
    rw [eq_C_of_natDegree_eq_zero hd]
    simp [S]
  have hn : p ≠ 0 := fun h => hd (by simp [h])
  obtain ⟨r,hr⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have hir : r.im = 0 := by
    by_contra h
    exact hn (hp r h hr)
  obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr hr
  have bn : b ≠ 0 := fun h => hn (by rw [hb,h,mul_zero])
  have bs : Safe b := by
    intro z hz he
    exact (hn (hp z hz (by rw [hb,eval_mul,he,mul_zero]))).elim
  have lt : b.natDegree < p.natDegree := by
    rw [hb, natDegree_mul (X_sub_C_ne_zero _) bn, natDegree_X_sub_C]
    omega
  have ih := (Safe.sign b bs a ha).1
  have hpos := size_pos (u := b.eval a) (fun h => bn (bs a ha h))
  have eq : S a (p.eval a) (p.derivative.eval a) =
      -(a.im^2 * ((b.eval a).re^2 + (b.eval a).im^2)) +
      ((a.re-r.re)^2 + a.im^2)*S a (b.eval a) (b.derivative.eval a) := by
    rw [hb]
    simp [S,derivative_mul,hir]
    ring
  have neg : S a (p.eval a) (p.derivative.eval a) < 0 := by
    rw [eq]
    exact add_neg_of_neg_of_nonpos (neg_neg_of_pos (by positivity))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ih)
  exact ⟨neg.le,fun h => (neg.ne h).elim⟩
termination_by p.natDegree

def step (t : ℝ) (p : ℂ[X]) : ℂ[X] := p.derivative + C (t : ℂ)*p

theorem step_sign (t : ℝ) (p : ℂ[X]) (a : ℂ) :
    S a (p.eval a) ((step t p).eval a) = S a (p.eval a) (p.derivative.eval a) := by
  unfold S
  apply congrArg (a.im * ·)
  simp [step]
  ring

theorem step_safe (t : ℝ) {p : ℂ[X]} (hp : Safe p) : Safe (step t p) := by
  intro a ha he
  have hd := (hp.sign _ a ha).2 (by rw [← step_sign t,he]; simp [S])
  rw [eq_C_of_natDegree_eq_zero hd] at he ⊢
  simp [step] at he
  simp [step, he]

def row (t : ℝ) (p : ℂ[X]) : ℕ → ℂ[X]
  | 0 => p
  | j+1 => step t (row t p j)

theorem row_safe (t : ℝ) {p : ℂ[X]} (hp : Safe p) (j : ℕ) : Safe (row t p j) := by
  induction j with
  | zero => exact hp
  | succ j ih => exact step_safe t ih

def Signs (a : ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ j, S a (z j) (z (j+1)) ≤ 0 ∧
    ∀ b : ℝ, S a (z (j+1) - b*z j) (z (j+2) - b*z (j+1)) ≤ 0

theorem row_signs (t : ℝ) {p : ℂ[X]} (hp : Safe p) {a : ℂ} (ha : a.im ≠ 0) :
    Signs a (fun j => (row t p j).eval a) := by
  intro j
  have hs := row_safe t hp j
  change S a ((row t p j).eval a) ((step t (row t p j)).eval a) ≤ 0 ∧ _
  refine ⟨by rw [step_sign]; exact (hs.sign _ a ha).1,?_⟩
  intro b
  have sub : row t p (j+1) - C (b:ℂ)*row t p j = step (t-b) (row t p j) := by
    rw [row]
    simp only [step,Complex.ofReal_sub,map_sub]
    ring
  have sub' : row t p (j+2) - C (b:ℂ)*row t p (j+1) =
      step t (row t p (j+1) - C (b:ℂ)*row t p j) := by
    change step t (row t p (j+1)) - C (b:ℂ)*step t (row t p j) = _
    simp only [step,map_sub,derivative_mul,derivative_C]; ring
  have v (f : ℂ[X]) : (b:ℂ)*f.eval a = (C (b:ℂ)*f).eval a := by simp
  rw [v,v,← eval_sub,← eval_sub,sub',sub,step_sign]
  exact ((step_safe (t-b) hs).sign _ a ha).1

#print axioms row_signs
end CubicAppell.Edge
end
end
section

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
end
end
section

/- The approximation uses only evaluations at the fixed point a. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Polynomial

def Law (q a c : ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, z (j+2) = (8*q + (a-4*q^2)*c)*z (j+1) +
    (-4*a - 4*q*(a-4*q^2)*c + j*c)*z j -
    j*(4+4*q*c)*z (j-1)

private theorem normalize {q a c : ℂ} {y : ℕ → ℂ}
    (hy : y 0 ≠ 0) (hs : Signs a y) (hl : Law q a c y) :
    ∃ z : ℕ → ℂ, ‖(z 0,z 1)‖ = 1 ∧ Signs a z ∧ Law q a c z := by
  let r := ‖(y 0,y 1)‖⁻¹
  have hn : (y 0,y 1) ≠ (0,0) := fun e => hy (congrArg Prod.fst e)
  have hnorm : ‖(y 0,y 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  refine ⟨fun j => (r:ℂ)*y j, ?_, ?_, ?_⟩
  · change ‖(r:ℂ) • (y 0,y 1)‖ = 1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ r by unfold r; positivity)]
    exact inv_mul_cancel₀ hnorm
  · intro j
    refine ⟨scaled a r _ _ (hs j).1,?_⟩
    intro b
    have he (v w : ℂ) : (r:ℂ)*v - b*((r:ℂ)*w) = (r:ℂ)*(v-b*w) := by ring
    rw [he,he]
    exact scaled _ _ _ _ ((hs j).2 b)
  · intro j
    dsimp only
    rw [hl j]; ring

def slope (i : ℕ) : ℝ := 1/((i:ℝ)+1)
def shift (q : ℝ) (i : ℕ) : ℝ := -8*((i:ℝ)+1)-4*q^2*slope i
def tilt (q : ℝ) (i : ℕ) : ℝ := 4*((i:ℝ)+1)+4*q
def level (i : ℕ) : ℕ := 16*(i+1)^3

private theorem coeffs (q : ℝ) (a : ℂ) (i : ℕ) :
    (A (slope i) (shift q i) (tilt q i)).eval a = 8*q+(a-4*(q:ℂ)^2)*slope i ∧
    (B (slope i) (shift q i) (tilt q i) (level i)).eval a =
      -4*a - 4*q*(a-4*(q:ℂ)^2)*slope i ∧
    (tilt q i:ℂ)*slope i = 4+4*(q:ℂ)*slope i := by
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  simp only [A,B,line,level,tilt,shift,slope,eval_add,eval_mul,eval_C,eval_X,
    eval_neg,eval_pow,eval_ofNat]
  push_cast
  refine ⟨by ring,?_,?_⟩ <;> field_simp
  ring

theorem approximants (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) (i : ℕ) :
    ∃ z : ℕ → ℂ, ‖(z 0,z 1)‖ = 1 ∧ Signs a z ∧ Law q a (slope i) z := by
  have hc : 0 < slope i := by unfold slope; positivity
  let p := H (slope i) (shift q i) (level i)
  let t := tilt q i
  apply normalize (y := fun j => (row t p j).eval a)
  · rw [row.eq_1]
    exact H_ne hc (shift q i) (level i) a ha
  · exact row_signs t (H_safe hc (shift q i) (level i)) ha
  · intro j
    obtain ⟨hA,hB,hc'⟩ := coeffs q a i
    dsimp only [t,p]
    rw [finite_row]
    simp only [eval_sub,eval_add,eval_mul,eval_C,hA,hB]
    rw [mul_assoc (j:ℂ) (tilt q i:ℂ),hc']

#print axioms approximants
end CubicAppell.Edge
end
end
section

/- A zero descends using two closed sign conditions, with no division. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge

private theorem back {a w u : ℂ} (ha : a.im ≠ 0) (j : ℝ) (hj : 0 ≤ j)
    (h : S a w u ≤ 0) (hd : S a (-u) (-4*a*u - 4*(j:ℂ)*w) ≤ 0) : u = 0 := by
  have eq : S a (-u) (-4*a*u - 4*(j:ℂ)*w) =
      4*a.im^2*(u.re^2+u.im^2) - 4*j*S a w u := by
    simp [S]; ring
  rw [eq] at hd
  by_contra hu
  have hpos := size_pos hu
  have hleft : 0 < 4*a.im^2*(u.re^2+u.im^2) := by positivity
  exact (not_lt.mpr hd) (sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hleft))

theorem descend {a q u v : ℂ} (ha : a.im ≠ 0) (hs : Signs a (jet q a u v)) (j : ℕ)
    (hz : jet q a u v (j+1) = 0) : jet q a u v j = 0 := by
  have hd := (hs j).2 1
  simp only [Complex.ofReal_one,one_mul] at hd
  cases j with
  | zero =>
    rw [jet.eq_3, jet.eq_1,jet.eq_2] at hd
    rw [jet.eq_2] at hz
    rw [jet.eq_1]
    apply back (w := 0) ha 0 le_rfl (by simp [S])
    simpa [hz,neg_mul] using hd
  | succ j =>
    rw [jet.eq_4,hz] at hd
    apply back ha ((j:ℝ)+1) (by positivity) (hs j).1
    simpa [neg_mul] using hd

theorem all_nonzero {a q u v : ℂ} (ha : a.im ≠ 0) (hs : Signs a (jet q a u v))
    (h : (u,v) ≠ (0,0)) (j : ℕ) : jet q a u v (j+1) ≠ 0 := by
  induction j with
  | zero =>
    intro hz
    have h0 : u = 0 := descend ha hs 0 hz
    have h1 : v = 0 := hz
    exact h (by rw [h0,h1])
  | succ j ih => exact fun hz => ih (descend ha hs (j+1) hz)

/-- The extra shift at level one also excludes a zero of the seed itself. -/
theorem full_nonzero {a u v : ℂ} (q : ℝ) (ha : a.im ≠ 0) (hs : Signs a (jet (q:ℂ) a u v))
    (h : (u,v) ≠ (0,0)) (j : ℕ) : jet (q:ℂ) a u v j ≠ 0 := by
  cases j with
  | succ j => exact all_nonzero ha hs h j
  | zero =>
    change u ≠ 0
    intro hz
    have hv : v ≠ 0 := fun he => h (by rw [hz,he])
    have hd := (hs 1).2 (8*q+1)
    have he : S a (jet (q:ℂ) a u v 2 - ((8*q+1:ℝ):ℂ)*jet (q:ℂ) a u v 1)
        (jet (q:ℂ) a u v 3 - ((8*q+1:ℝ):ℂ)*jet (q:ℂ) a u v 2) =
        4*a.im^2*(v.re^2+v.im^2) := by
      simp [jet,hz,S]; ring
    have hvp := size_pos hv
    exact (not_lt.mpr hd) (he.symm ▸ (show 0 < 4*a.im^2*(v.re^2+v.im^2) by positivity))

#print axioms all_nonzero
#print axioms full_nonzero
end CubicAppell.Edge
end
end
section

/- Compactness is used only in the two-dimensional space of initial data. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Filter Topology

private theorem zero_law (q a u v : ℂ) : Law q a 0 (jet q a u v) := by
  intro j
  cases j with
  | zero => simp [jet]; ring
  | succ j =>
    rw [jet.eq_4]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring

private theorem jets_limit {q a u v : ℂ} {z : ℕ → ℕ → ℂ} {c : ℕ → ℂ}
    (h : ∀ k, Law q a (c k) (z k))
    (hc : Tendsto c atTop (𝓝 0))
    (h0 : Tendsto (fun k => z k 0) atTop (𝓝 u))
    (h1 : Tendsto (fun k => z k 1) atTop (𝓝 v)) (n : ℕ) :
    Tendsto (fun k => z k n) atTop (𝓝 (jet q a u v n)) := by
  have const (x : ℂ) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | j+2 =>
      have a1 := (const (8*q)).add ((const (a-4*q^2)).mul hc)
      have a2 := ((const (-4*a)).sub ((const (4*q*(a-4*q^2))).mul hc)).add
        ((const j).mul hc)
      have a3 := (const j).mul ((const 4).add ((const (4*q)).mul hc))
      rw [zero_law q a u v j]
      simp_rw [fun k => h k j]
      exact ((a1.mul (ih (j+1) (by omega))).add (a2.mul (ih j (by omega)))).sub
        (a3.mul (ih (j-1) (by omega)))

private theorem closed_S {a u v : ℂ} {x y : ℕ → ℂ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (h : ∀ i, S a (x i) (y i) ≤ 0) : S a u v ≤ 0 := by
  have hc : Continuous (fun b : ℂ × ℂ => S a b.1 b.2) := by unfold S; fun_prop
  exact le_of_tendsto' ((hc.tendsto (u,v)).comp (hx.prodMk_nhds hy)) h

private theorem closed_signs {a : ℂ} {z : ℕ → ℕ → ℂ} {f : ℕ → ℂ}
    (ht : ∀ j, Tendsto (fun k => z k j) atTop (𝓝 (f j)))
    (hs : ∀ k, Signs a (z k)) : Signs a f := by
  intro j
  refine ⟨closed_S (ht j) (ht (j+1)) (fun i => (hs i j).1),?_⟩
  intro b
  have hb : Tendsto (fun _ : ℕ => (b:ℂ)) atTop (𝓝 b) := tendsto_const_nhds
  exact closed_S ((ht (j+1)).sub (hb.mul (ht j))) ((ht (j+2)).sub (hb.mul (ht (j+1))))
    (fun i => (hs i j).2 b)

theorem witness (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) :
    ∃ u v : ℂ, ∀ j : ℕ, jet (q:ℂ) a u v j ≠ 0 := by
  choose z hz hs hl using approximants q ha
  have mem (i : ℕ) : (z i 0,z i 1) ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    simpa [Metric.mem_sphere,dist_zero_right] using hz i
  obtain ⟨b,hb,φ,hφ,ht⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).tendsto_subseq mem
  have hn : (b.1,b.2) ≠ (0,0) := by
    change b ≠ 0
    intro he
    simp [he] at hb
  have hc : Tendsto (fun i => (slope (φ i):ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa only [Complex.ofReal_zero, Function.comp_def, slope] using
      (Complex.continuous_ofReal.tendsto 0).comp h
  have hu : Tendsto (fun k => z (φ k) 0) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp ht
  have hv : Tendsto (fun k => z (φ k) 1) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp ht
  have lim := jets_limit (z := fun i => z (φ i)) (u := b.1) (v := b.2)
    (fun i => hl (φ i)) hc hu hv
  exact ⟨b.1,b.2, full_nonzero q ha (closed_signs lim (fun i => hs (φ i))) hn⟩

#print axioms witness
end CubicAppell.Edge
end
end
section

/- A4: multiple roots of the exponential-coefficient family at real heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell

/-- For a prescribed nonreal point there is one entire solution that
    works for every derivative order at this point, including order zero. -/
theorem entire_witness (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) :
    ∃ f : ℂ → ℂ, Solves q f ∧ ∀ j : ℕ, iteratedDeriv j f a ≠ 0 := by
  obtain ⟨u,v,hn⟩ := Edge.witness q ha
  obtain ⟨f,hf,hu,hv⟩ := entire_pair (q:ℂ) a u v
  refine ⟨f,hf,fun j => ?_⟩
  rw [hf.jet_eq,hu,hv]
  exact hn j

/-- No degree has a nonreal multiple zero when the heat is real. -/
theorem multiple_real (q : ℝ) (m : ℕ) (a : ℂ)
    (hz : cubic q m a = 0) (hd : deriv (cubic q m) a = 0) : a.im = 0 := by
  match m with
  | 0 => simp [cubic_as_eval,P] at hz
  | 1 => rw [cubic_deriv] at hd; simp [P] at hd
  | n+2 =>
    by_contra h
    obtain ⟨f,hf,hn⟩ := entire_witness q h
    exact hn (n+2) ((cubic_double_iff (q:ℂ) a n).mp ⟨hz,hd⟩ f hf)

/-- The coefficient function and both derivatives are taken over the complex numbers. -/
theorem real_and_double (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    a.im = 0 ∧ deriv (deriv (cubic q (n+2))) a ≠ 0 :=
  ⟨multiple_real q (n+2) a hz hd,cubic_second_ne hz hd⟩

#check entire_witness
#check multiple_real
#check real_and_double
#print axioms entire_witness
#print axioms multiple_real
#print axioms real_and_double
end CubicAppell
end
end
section

/- Transfer the real boundary result to the coefficient function over C. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
open Polynomial

theorem eval_real (q x : ℝ) (m : ℕ) : (P (q:ℂ) m).eval (x:ℂ) = Complex.ofReal ((P q m).eval x) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [P]
    | 1 => simp [P]
    | 2 => simp [P]
    | j+3 =>
      rw [P.eq_4 _ j, P.eq_4 _ j]
      simp only [eval_add,eval_mul,eval_C,eval_X,ih j (by omega),ih (j+1) (by omega),
        ih (j+2) (by omega)]
      push_cast
      rfl

theorem eval_real_deriv (q x : ℝ) (m : ℕ) :
    (P (q:ℂ) (m+1)).derivative.eval (x:ℂ) = Complex.ofReal ((P q (m+1)).derivative.eval x) := by
  rw [appell,appell,eval_mul,eval_mul,eval_C,eval_C,eval_real]
  push_cast
  rfl

/-- At real heat every distinct real zero is strictly to the left of a contact. -/
theorem rightmost (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0)
    (b : ℂ) (hb : cubic q (n+2) b = 0) (hr : b.im = 0) (hne : b ≠ a) :
    b.re < a.re := by
  have ha := multiple_real q _ a hz hd
  have ra : (a.re:ℂ) = a := Complex.ext rfl ha.symm
  have rb : (b.re:ℂ) = b := Complex.ext rfl hr.symm
  have distinct : b.re ≠ a.re := fun he => hne (rb.symm.trans ((congrArg Complex.ofReal he).trans ra))
  rw [← ra,cubic_as_eval] at hz
  rw [← ra,cubic_deriv] at hd
  rw [← rb,cubic_as_eval] at hb
  have za : (P q (n+2)).eval a.re = 0 := Complex.ofReal_eq_zero.mp ((eval_real q _ _).symm.trans hz)
  have da : (P q (n+2)).derivative.eval a.re = 0 :=
    Complex.ofReal_eq_zero.mp ((eval_real_deriv q a.re (n+1)).symm.trans hd)
  have zb : (P q (n+2)).eval b.re = 0 := Complex.ofReal_eq_zero.mp ((eval_real q _ _).symm.trans hb)
  exact lt_of_le_of_ne (le_of_not_gt fun h => Boundary.no_root_right za da h zb) distinct

/-- Conditional uniqueness over the whole complex plane. -/
theorem unique_contact (q : ℝ) (n : ℕ) (a b : ℂ)
    (ha : cubic q (n+2) a = 0) (da : deriv (cubic q (n+2)) a = 0)
    (hb : cubic q (n+2) b = 0) (db : deriv (cubic q (n+2)) b = 0) : a = b := by
  by_contra h
  exact (rightmost q n a ha da b hb (multiple_real q _ b hb db) (Ne.symm h)).not_ge
    (rightmost q n b hb db a ha (multiple_real q _ a ha da) h).le

/-- One double location, at the right edge, with every other zero simple. -/
theorem collision_location (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    a.im = 0 ∧ deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
    ∀ b : ℂ, cubic q (n+2) b = 0 → b ≠ a →
      deriv (cubic q (n+2)) b ≠ 0 ∧ (b.im = 0 → b.re < a.re) := by
  obtain ⟨hr,hs⟩ := real_and_double q n a hz hd
  exact ⟨hr,hs,fun b hb hne =>
    ⟨fun db => hne (unique_contact q n b a hb db hz hd),fun h => rightmost q n a hz hd b hb h hne⟩⟩

#check collision_location
#print axioms rightmost
#print axioms unique_contact
#print axioms collision_location
end CubicAppell
end
end
section

/- Use the derivative divided by the degree as the first resultant argument. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Event
open Polynomial

def clock (n : ℕ) : ℂ[X] := resultant (F (n+1)) (F (n+2)) (n+1) (n+2)

theorem clock_eval (q : ℂ) (n : ℕ) :
    (clock n).eval q = resultant (P q (n+1)) (P q (n+2)) (n+1) (n+2) := by
  rw [← specialize q (n+1),← specialize q (n+2),resultant_map_map]
  rfl

theorem common (q a : ℂ) (n : ℕ) :
    ((P q (n+1)).eval a = 0 ∧ (P q (n+2)).eval a = 0) ↔
    (cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0) := by
  have hn : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [cubic_deriv,cubic_as_eval]
  simp only [appell,eval_mul,eval_C,mul_eq_zero,hn,false_or]
  exact and_comm

theorem coprime_iff (p r : ℂ[X]) :
    IsCoprime p r ↔ ∀ a : ℂ, p.eval a ≠ 0 ∨ r.eval a ≠ 0 := by
  simpa only [coe_aeval_eq_eval] using isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p r

theorem clock_zero (q : ℂ) (n : ℕ) :
    (clock n).eval q = 0 ↔ ∃ a : ℂ, cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 := by
  have h := resultant_eq_zero_iff (f := P q (n+1)) (g := P q (n+2))
  rw [(shape_P q (n+1)).2,(shape_P q (n+2)).2,coprime_iff] at h
  rw [clock_eval,h]
  constructor
  · intro he
    have hn := he.2
    push Not at hn
    obtain ⟨a,ha⟩ := hn
    exact ⟨a,(common q a n).mp ha⟩
  · rintro ⟨a,ha⟩
    have hh := (common q a n).mpr ha
    exact ⟨Or.inl (shape_P q (n+1)).1.ne_zero,
      fun k => (k a).elim (fun h => h hh.1) (fun h => h hh.2)⟩

theorem residual_coprime (q : ℝ) (n : ℕ) (a : ℂ) (h : ℂ[X])
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0)
    (fac : P (q:ℂ) (n+1) = (X - C a)*h) :
    IsCoprime h (P (q:ℂ) (n+2)) := by
  apply (coprime_iff _ _).mpr
  intro b
  by_contra! he
  have hg : (P (q:ℂ) (n+1)).eval b = 0 := by rw [fac,eval_mul,he.1,mul_zero]
  obtain ⟨hb,db⟩ := (common q b n).mp ⟨hg,he.2⟩
  have e := unique_contact q n a b hz hd hb db
  subst b
  have h2 := (real_and_double q n a hz hd).2
  rw [cubic_deriv,((P (q:ℂ) (n+2)).derivative.hasDerivAt a).deriv] at h2
  apply h2
  rw [appell _ (n+1),fac]
  simp [derivative_mul,he.1]

theorem residual_unit (q : ℝ) (n : ℕ) (a d : ℂ) (h : E[X])
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0)
    (fac : liftP q (n+1) = (X - C (pair a d))*h) :
    base (resultant h (liftP q (n+2)) h.natDegree (n+2)) ≠ 0 := by
  have hm : h.Monic := (monic_X_sub_C _).of_mul_monic_left
    (fac ▸ (lift_shape q (n+1)).1)
  have e := congrArg (Polynomial.map base) fac
  rw [reduction,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,base_pair] at e
  have ne := resultant_ne_zero _ _ (residual_coprime q n a _ hz hd e)
  rw [hm.natDegree_map,(shape_P q (n+2)).2] at ne
  rw [← resultant_map_map,reduction]
  exact ne

#print axioms residual_unit
end CubicAppell.Event
end
end
section

/- A unique double point gives a first-order zero of the adjacent resultant. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Event
open Polynomial

theorem moving_factor (q a : ℂ) (n : ℕ)
    (hz : (P q (n+2)).eval a = 0) (hd : (P q (n+2)).derivative.eval a = 0) :
    ∃ (d : ℂ) (h : E[X]), liftP q (n+1) = (X - C (pair a d))*h := by
  have hn := noTriple q a n hz hd
  have he : (P q (n+1)).derivative.eval a ≠ 0 := by
    intro hh
    apply hn
    rw [appell _ (n+1),derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,hh,mul_zero]
  have hc : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [appell,eval_mul,eval_C] at hd
  have hg := (mul_eq_zero.mp hd).resolve_left hc
  refine ⟨-(P q (n+1)).derivative.derivative.eval a / (P q (n+1)).derivative.eval a, ?_⟩
  apply dvd_iff_isRoot.mpr
  rw [IsRoot,eval_lift,hg]
  apply TrivSqZeroExt.ext
  · simp
  · simp only [vel_pair,TrivSqZeroExt.snd_zero]
    field_simp
    ring

private theorem split_clock (q a d : ℂ) (n : ℕ) (h : E[X])
    (fac : liftP q (n+1) = (X - C (pair a d))*h) :
    atHeat q (clock n) = (liftP q (n+2)).eval (pair a d) *
      resultant h (liftP q (n+2)) h.natDegree (n+2) := by
  have hh := (monic_X_sub_C _).of_mul_monic_left (show ((X-C (pair a d))*h).Monic by
    rw [← fac]; exact (lift_shape q (n+1)).1)
  have deg : (X-C (pair a d)).natDegree + h.natDegree = n+1 := by
    rw [← (monic_X_sub_C _).natDegree_mul hh, ← fac,(lift_shape q (n+1)).2]
  have hf := (lift_shape q (n+2)).2.le
  have split := resultant_mul_left (X-C (pair a d)) h (liftP q (n+2)) (n+2) hf
  rw [deg,← fac,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hf] at split
  rw [clock,← resultant_map_map]
  exact split

theorem clock_simple (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    (clock n).derivative.eval (q:ℂ) ≠ 0 := by
  have hu := hz
  have hv := hd
  rw [cubic_as_eval] at hu
  rw [cubic_deriv] at hv
  dsimp only at hu hv
  have hn := noTriple (q:ℂ) a n hu hv
  obtain ⟨d,h,fac⟩ := moving_factor (q:ℂ) a n hu hv
  have hr := residual_unit q n a d h hz hd fac
  change (atHeat q (clock n)).snd ≠ 0
  rw [split_clock _ _ _ _ _ fac,eval_lift,DualNumber.snd_mul,val_pair,vel_pair,hu,hv,
    zero_mul,zero_add,zero_mul,add_zero]
  exact mul_ne_zero hn hr

#print axioms moving_factor
#print axioms clock_simple
end CubicAppell.Event
end
end
section

/- The actual polynomial discriminant with its ordinary complex heat derivative. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
namespace Event
open Polynomial

def scale (n : ℕ) : ℂ :=
  ((-1:ℂ)^((n+2)*(n+1)/2))⁻¹ *
    ((((n+1:ℕ):ℂ)+1)^(n+2) * (-1:ℂ)^((n+2)*(n+1)))

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  have h : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  unfold scale
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (by norm_num)))

theorem discr_identity (n : ℕ) (t : ℂ) :
    (P t (n+2)).discr = scale n * (clock n).eval t := by
  obtain ⟨hm,hdeg⟩ := shape_P t (n+2)
  have hp : 0 < (P t (n+2)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have he := resultant_deriv hp
  rw [hdeg,hm.leadingCoeff,mul_one,show n+2-1 = n+1 by omega,appell _ (n+1),
    resultant_C_mul_right,resultant_comm] at he
  rw [scale,clock_eval,mul_assoc]
  apply (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))).mpr
  rw [← he]; ring

end Event
open Event

theorem discr_contact (t : ℂ) (n : ℕ) :
    (P t (n+2)).discr = 0 ↔ ∃ a : ℂ, cubic t (n+2) a = 0 ∧
      deriv (cubic t (n+2)) a = 0 := by
  rw [discr_identity,mul_eq_zero,clock_zero]
  simp only [scale_ne,false_or]

theorem simple_heat (q : ℝ) (n : ℕ) (hz : (P (q:ℂ) (n+2)).discr = 0) :
    deriv (fun t : ℂ => (P t (n+2)).discr) (q:ℂ) ≠ 0 := by
  obtain ⟨a,ha,hd⟩ := (discr_contact _ n).mp hz
  have hf : (fun t : ℂ => (P t (n+2)).discr) =
      fun t => scale n * (clock n).eval t := funext (discr_identity n)
  rw [hf,(((clock n).hasDerivAt (q:ℂ)).const_mul (scale n)).deriv]
  exact mul_ne_zero (scale_ne n) (clock_simple q n a ha hd)

/-- At any real zero of the degree n+2 heat discriminant the parameter
    derivative is nonzero and there is precisely one double location.
    All other zeros are simple and all other real zeros are smaller. -/
theorem real_event (q : ℝ) (n : ℕ) (hz : (P (q:ℂ) (n+2)).discr = 0) :
    deriv (fun t : ℂ => (P t (n+2)).discr) (q:ℂ) ≠ 0 ∧
    ∃ a : ℂ, cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      a.im = 0 ∧ deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      ∀ b : ℂ, cubic q (n+2) b = 0 → b ≠ a →
        deriv (cubic q (n+2)) b ≠ 0 ∧ (b.im = 0 → b.re < a.re) := by
  obtain ⟨a,ha,hd⟩ := (discr_contact _ n).mp hz
  exact ⟨simple_heat q n hz,a,ha,hd,collision_location q n a ha hd⟩

#check discr_contact
#check real_event
#print axioms Event.discr_identity
#print axioms discr_contact
#print axioms simple_heat
#print axioms real_event
end CubicAppell
end
end
