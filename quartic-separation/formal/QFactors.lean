import QSeries

/- Peel off one simple critical point at a time. Other roots of the
   critical polynomial need not be simple, real, or lifted at all. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event
open scoped Classical

theorem lift_simple (f : S[X]) (hf : f.Monic) (a : ℂ)
    (ha : (f.map red).eval a = 0)
    (hs : (f.map red).derivative.eval a ≠ 0) :
    ∃ b : S, red b = a ∧ f.eval b = 0 := by
  let I : Ideal S := Ideal.span {s}
  let a₀ : S := PowerSeries.C a
  have h₀ : red a₀ = a := by simp [red,a₀]
  have ev (g : S[X]) : red (g.eval a₀) = (g.map red).eval a := by
    rw [← eval₂_at_apply,eval_map,h₀]
  have hr : f.eval a₀ ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    exact (ev f).trans ha
  have hu : IsUnit (f.derivative.eval a₀) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (red _)
    rw [ev,← derivative_map,isUnit_iff_ne_zero]
    exact hs
  obtain ⟨b,hb,hm⟩ := HenselianRing.is_henselian (I := I) f hf a₀ hr
    (hu.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff] at hm
  exact ⟨b, sub_eq_zero.mp (by rw [← h₀,← map_sub]; exact hm), hb⟩

theorem empty_order (f g : S[X]) (hf : f.Monic) (hg : g.Monic)
    (h : ∀ a : ℂ, (f.map red).eval a ≠ 0 ∨ (g.map red).eval a ≠ 0) :
    (resultant f g f.natDegree g.natDegree).order = 0 := by
  have ne := resultant_ne_zero _ _ ((coprime_iff _ _).mpr h)
  rw [hf.natDegree_map,hg.natDegree_map,resultant_map_map] at ne
  exact PowerSeries.order_zero_of_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne))

/-- A local resultant count. Only the common roots of the reductions
    need be simple on the first side. Each lifted evaluation on the
    second side is required to have order one. -/
theorem count_resultant (f g : S[X]) (hf : f.Monic) (hg : g.Monic)
    (t : Finset ℂ)
    (sites : ∀ a, a ∈ t ↔ (f.map red).eval a = 0 ∧ (g.map red).eval a = 0)
    (simple : ∀ a ∈ t, (f.map red).derivative.eval a ≠ 0)
    (one : ∀ b : S, red b ∈ t → (g.eval b).order = 1) :
    (resultant f g f.natDegree g.natDegree).order = ↑t.card := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero]
    apply empty_order _ _ hf hg
    intro a
    by_contra! h
    exact Finset.notMem_empty a ((sites a).mpr h)
  | @insert a t ha ih =>
    have hin := Finset.mem_insert_self a t
    have hs := simple a hin
    obtain ⟨b,hb,hroot⟩ := lift_simple f hf a ((sites a).mp hin).1 hs
    obtain ⟨r,fr⟩ := dvd_iff_isRoot.mpr (show f.IsRoot b from hroot)
    have hr := (monic_X_sub_C b).of_mul_monic_left (show ((X-C b)*r).Monic by
      rw [← fr]; exact hf)
    have fac : f.map red = (X - C a) * r.map red := by
      rw [fr,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hb]
    have ra : (r.map red).eval a ≠ 0 := by
      simpa [fac,derivative_mul] using hs
    have nextSites (x : ℂ) :
        x ∈ t ↔ (r.map red).eval x = 0 ∧ (g.map red).eval x = 0 := by
      by_cases hx : x = a
      · subst x
        simp [ha,ra]
      · have ht := sites x
        simpa [fac,eval_mul,sub_ne_zero.mpr hx,hx] using ht
    have nextSimple (x : ℂ) (hx : x ∈ t) : (r.map red).derivative.eval x ≠ 0 := by
      intro h
      apply simple x (Finset.mem_insert_of_mem hx)
      rw [fac,derivative_mul,eval_add,eval_mul,eval_mul,((nextSites x).mp hx).1,h,
        mul_zero,mul_zero,add_zero]
    have tail := ih r hr nextSites nextSimple (fun c hc => one c (Finset.mem_insert_of_mem hc))
    have deg : f.natDegree = (X-C b).natDegree + r.natDegree := by
      rw [fr,(monic_X_sub_C b).natDegree_mul hr]
    have split := resultant_mul_left (X-C b) r g g.natDegree le_rfl
    rw [← deg,← fr,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl] at split
    rw [split,PowerSeries.order_mul,tail,one b (hb ▸ hin),Finset.card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one,add_comm]

#print axioms lift_simple
#print axioms count_resultant
end CubicAppell.Multiplicity
