import Heat
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor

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
