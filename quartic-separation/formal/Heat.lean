import Bridge
import Mathlib.RingTheory.Polynomial.Resultant.Basic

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
