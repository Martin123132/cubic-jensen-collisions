import Q1
import Degree

/- Count the total contact mass using only polynomial scaling. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Census
open scoped Classical

/-- Reciprocal heat scaling: at x=0 the cubic coefficient disappears. -/
def top (m : ℕ) := discForm 1 (C (1/4)*X^3) m

theorem top_zero (m : ℕ) : (top m).eval 0 ≠ 0 := by
  rw [top,form_eval,eval_one,eval_mul,eval_pow,eval_X,zero_pow (by decide : 3 ≠ 0),mul_zero]
  exact herm_discr one_ne_zero _

theorem top_scale (m : ℕ) (x : ℂ) (hx : x ≠ 0) :
    (top m).eval x = x^(mass m) * (heatD m).eval ((x^2)⁻¹) := by
  rw [top,form_eval,eval_one,eval_mul,eval_C,eval_pow,eval_X,heatD_eval,← at_quarter,mass,
      ← disc_scale _ _ _ hx,inv_mul_cancel₀ (pow_ne_zero 2 hx)]

theorem reciprocal_heat (m : ℕ) :
    X^(mass m) * (heatD m).reverse.comp (X^2) =
      X^(2*(heatD m).natDegree) * top m := by
  apply off_zero
  intro x hx
  rw [eval_mul,eval_comp,eval_mul,eval_pow,eval_pow,eval_pow,eval_X,
      reverse_value _ _ (pow_ne_zero 2 hx),top_scale _ _ hx,← pow_mul]
  ring

theorem heat_degree (m : ℕ) :
    (heatD m).natDegree = m*(m-1)/2 := by
  have hn : ((heatD m).reverse.comp (X^2)).eval 0 ≠ 0 := by
    rw [eval_comp,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
        ← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr (heatD_ne m)
  have h := exact_ord (reciprocal_heat m) (top_zero m)
  rw [exact_ord (k := mass m) rfl hn] at h
  unfold mass at h
  omega

/-- Count each heat exactly once, and at it each double location exactly once. -/
theorem total_contacts (m : ℕ) :
    ∑ q ∈ (heatD m).roots.toFinset, {a : ℂ | (P q m).rootMultiplicity a = 2}.ncard =
      m*(m-1)/2 := by
  calc
    _ = ∑ q ∈ (heatD m).roots.toFinset, (heatD m).roots.count q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [count_roots,(all_heats m q).2]
    _ = (heatD m).roots.card := Multiset.toFinset_sum_count_eq _
    _ = (heatD m).natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits _)
    _ = _ := heat_degree m

#check total_contacts
#print axioms heat_degree
#print axioms total_contacts
end CubicAppell.Multiplicity
