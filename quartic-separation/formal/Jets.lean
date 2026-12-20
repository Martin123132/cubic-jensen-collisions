import Core
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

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
