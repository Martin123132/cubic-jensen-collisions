import Series
import Existence
import Mathlib.Analysis.Calculus.Deriv.Polynomial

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
