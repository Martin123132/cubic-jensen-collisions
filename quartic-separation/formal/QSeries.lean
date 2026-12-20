import HeatOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/- Work at heat q+s. Keep all powers of s in the resultant; use the
   dual-number computation from A8 only on individual contact factors. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event Census

abbrev S := PowerSeries ℂ
abbrev red : S →+* ℂ := PowerSeries.constantCoeff
abbrev s : S := PowerSeries.X

def shiftHeat (q : ℂ) : ℂ[X] →+* S :=
  eval₂RingHom PowerSeries.C (PowerSeries.C q + s)

theorem red_shift (q : ℂ) : red.comp (shiftHeat q) = evalRingHom q := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [shiftHeat,red]
  · simp [shiftHeat,red,s]

theorem shift_order (q : ℂ) (p : ℂ[X]) (hp : p ≠ 0) :
    (shiftHeat q p).order = ↑(p.rootMultiplicity q) := by
  obtain ⟨g,he,hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp q
  have hu : IsUnit (shiftHeat q g) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit ((red.comp (shiftHeat q)) g)
    rw [red_shift,coe_evalRingHom,isUnit_iff_ne_zero]
    exact fun hz => hg (dvd_iff_isRoot.mpr hz)
  have ht : shiftHeat q (X - C q) = s := by simp [shiftHeat]
  conv_lhs => rw [he]
  rw [map_mul,map_pow,ht,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hu,add_zero]
  exact PowerSeries.order_X_pow _

def jet1 : S →+* E where
  toFun f := pair (red f) (PowerSeries.coeff 1 f)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by apply TrivSqZeroExt.ext <;> simp
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp only [vel_pair,val_pair,PowerSeries.coeff_one_mul,red]
      ring

theorem jet_shift (q : ℂ) : jet1.comp (shiftHeat q) = atHeat q := by
  apply Polynomial.ringHom_ext
  · intro a
    apply TrivSqZeroExt.ext <;> simp [jet1,shiftHeat,red,atHeat]
  · apply TrivSqZeroExt.ext <;> simp [jet1,shiftHeat,red,s,atHeat]

def family (q : ℂ) (m : ℕ) : S[X] := (F m).map (shiftHeat q)

theorem family_red (q : ℂ) (m : ℕ) : (family q m).map red = P q m := by
  rw [family,Polynomial.map_map,red_shift,specialize]

theorem family_shape (q : ℂ) (m : ℕ) :
    (family q m).Monic ∧ (family q m).natDegree = m :=
  ⟨(shape m).1.map _, ((shape m).1.natDegree_map _).trans (shape m).2⟩

theorem first_order (u : S) (h : red u = 0) (h1 : PowerSeries.coeff 1 u ≠ 0) :
    u.order = 1 := by
  obtain ⟨v,hv⟩ := PowerSeries.X_dvd_iff.mpr h
  rw [hv,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff] at h1
  have hunit := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h1)
  rw [hv,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hunit,add_zero,
    PowerSeries.order_X]

theorem contact_order (q : ℂ) (n : ℕ) (b : S)
    (h : (P q (n+2)).eval (red b) = 0)
    (h' : (P q (n+2)).derivative.eval (red b) = 0) :
    ((family q (n+2)).eval b).order = 1 := by
  have hj : jet1 ((family q (n+2)).eval b) =
      pair 0 ((P q (n+2)).derivative.derivative.eval (red b)) := by
    rw [← eval₂_at_apply,← eval_map,family,Polynomial.map_map,jet_shift]
    change (liftP q (n+2)).eval (pair (red b) (PowerSeries.coeff 1 b)) = _
    rw [eval_lift,h,h',zero_mul,add_zero]
  apply first_order
  · exact congrArg TrivSqZeroExt.fst hj
  · have h1 := congrArg TrivSqZeroExt.snd hj
    exact fun hz => noTriple q _ n h h' (h1.symm.trans hz)

#print axioms shift_order
#print axioms contact_order
end CubicAppell.Multiplicity
