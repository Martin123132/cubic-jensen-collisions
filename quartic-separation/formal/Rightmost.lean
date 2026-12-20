import Ordering
import Exclusion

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
