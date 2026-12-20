import QFactors

/- Complex heat multiplicities for the actual A8 discriminant. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event Census
open scoped Classical

def contacts (q : ℂ) (m : ℕ) : Finset ℂ :=
  (P q m).roots.toFinset.filter (fun x => (P q m).derivative.eval x = 0)

theorem mem_contacts (q a : ℂ) (m : ℕ) :
    a ∈ contacts q m ↔ (P q m).eval a = 0 ∧ (P q m).derivative.eval a = 0 := by
  rw [contacts,Finset.mem_filter,Multiset.mem_toFinset,mem_roots (shape_P q m).1.ne_zero]
  rfl

theorem double_iff (q a : ℂ) (m : ℕ) :
    (P q m).rootMultiplicity a = 2 ↔ a ∈ contacts q m := by
  rw [mem_contacts]
  have hh := one_lt_rootMultiplicity_iff_isRoot (t := a) (shape_P q m).1.ne_zero
  constructor
  · intro he
    exact hh.mp (by omega)
  · rintro ⟨h,h'⟩
    have lower := hh.mpr ⟨h,h'⟩
    match m with
    | 0 => simp [P] at h
    | 1 => simp [P] at h'
    | n+2 =>
      by_contra ht
      have h3 : 2 < (P q (n+2)).rootMultiplicity a := by omega
      exact noTriple q a n h h' (isRoot_iterate_derivative_of_lt_rootMultiplicity h3)

theorem adjacent (q a : ℂ) (n : ℕ) :
    a ∈ contacts q (n+2) ↔
      (P q (n+1)).eval a = 0 ∧ (P q (n+2)).eval a = 0 := by
  rw [mem_contacts,common,cubic_deriv,cubic_as_eval]

theorem critical_simple (q a : ℂ) (n : ℕ) (ha : a ∈ contacts q (n+2)) :
    (P q (n+1)).derivative.eval a ≠ 0 := by
  obtain ⟨h,h'⟩ := (mem_contacts q a _).mp ha
  intro hz
  apply noTriple q a n h h'
  rw [appell _ (n+1),derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,hz,mul_zero]

theorem clock_order (q : ℂ) (n : ℕ) :
    (shiftHeat q (clock n)).order = ↑(contacts q (n+2)).card := by
  have hc := count_resultant (family q (n+1)) (family q (n+2))
    (family_shape _ _).1 (family_shape _ _).1 (contacts q (n+2))
  rw [(family_shape q (n+1)).2,(family_shape q (n+2)).2] at hc
  rw [clock,← resultant_map_map]
  apply hc
  · intro a
    rw [family_red,family_red,adjacent]
  · intro a ha
    rw [family_red]
    exact critical_simple q a n ha
  · intro b hb
    obtain ⟨h,h'⟩ := (mem_contacts _ _ _).mp hb
    exact contact_order q n b h h'

theorem disc_clock_eq (n : ℕ) :
    heatD (n+2) = C (Event.scale n) * clock n := by
  apply Polynomial.funext
  intro q
  rw [heatD_eval,discr_identity,eval_mul,eval_C]

theorem contacts_order (q : ℂ) (m : ℕ) :
    (heatD m).rootMultiplicity q = (contacts q m).card := by
  by_cases hm : m < 2
  · have hsmall : (heatD m).eval q = 1 := by
      rw [heatD_eval]
      interval_cases m
      · simpa [P] using (discr_C (1:ℂ))
      · exact discr_of_degree_eq_one (by simp [P])
    have hne : ¬(heatD m).IsRoot q := fun h => one_ne_zero (hsmall.symm.trans h)
    rw [rootMultiplicity_eq_zero hne]
    interval_cases m <;> simp [contacts,P]
  · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
    have hu : IsUnit (shiftHeat q (C (Event.scale n))) :=
      ((isUnit_iff_ne_zero.mpr (scale_ne n)).map C).map (shiftHeat q)
    have he := shift_order q _ (heatD_ne (n+2))
    conv_lhs at he => rw [disc_clock_eq,map_mul,PowerSeries.order_mul,
      PowerSeries.order_zero_of_isUnit hu,zero_add,clock_order]
    exact_mod_cast he.symm

/-- Every complex heat, including regular parameters and all small degrees.
    The set contains locations, not occurrences in a multiset of roots. -/
theorem all_heats (m : ℕ) (q : ℂ) :
    {a : ℂ | (P q m).rootMultiplicity a = 2}.Finite ∧
    (heatD m).rootMultiplicity q =
      {a : ℂ | (P q m).rootMultiplicity a = 2}.ncard := by
  have h : {a : ℂ | (P q m).rootMultiplicity a = 2} = (contacts q m : Set ℂ) :=
    Set.ext fun a => double_iff q a m
  rw [h,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,contacts_order q m⟩

#check all_heats
#print axioms double_iff
#print axioms clock_order
#print axioms contacts_order
#print axioms all_heats
end CubicAppell.Multiplicity
