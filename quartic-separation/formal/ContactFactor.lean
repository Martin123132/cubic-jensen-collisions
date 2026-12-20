import FirstOrder
import Rightmost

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
