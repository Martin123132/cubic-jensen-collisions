import Conservation

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def delta (m : ℕ) := if m%3 = 2 then 1 else 0

theorem event_counts (m : ℕ) :
    (events m).card = m/2 ∧ ((events m).filter (· < 0)).card = m/3 ∧
      (0 ∈ events m ↔ m%3 = 2) := by
  match m with
  | 0 | 1 =>
    have hem : ∀ k, k < 2 → events k = ∅ := by
      intro k hk
      ext x
      simp [events,small_heats hk]
    simp [hem 0 (by decide),hem 1 (by decide)]
  | n+2 => exact ⟨total n,negative n,origin_event n⟩

theorem signed_card (S : Finset ℝ) :
    (S.filter (· < 0)).card + (if 0 ∈ S then 1 else 0) + (S.filter (0 < ·)).card = S.card := by
  have h : ∀ x : ℝ, (if x < 0 then 1 else 0) + (if x = 0 then 1 else 0) +
      (if 0 < x then 1 else 0) = (1:ℕ) := by
    intro x
    rcases lt_trichotomy x 0 with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne',h.not_gt]
  rw [Finset.card_filter,Finset.card_filter,← Finset.sum_ite_eq' S 0 (fun _ => (1:ℕ)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp only [h,Finset.sum_const,smul_eq_mul,mul_one]

theorem num_sign (m : ℕ) (r : ℝ → Prop) [DecidablePred r] :
    {q : ℝ | r q ∧ (P (q:ℂ) m).discr = 0}.ncard = ((events m).filter r).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [and_comm]

/-- Every degree, including the two constant-discriminant cases. -/
theorem heat_census (m : ℕ) :
    {q : ℝ | (P (q:ℂ) m).discr = 0}.Finite ∧
    {q : ℝ | (P (q:ℂ) m).discr = 0}.ncard = m/2 ∧
    {q : ℝ | q < 0 ∧ (P (q:ℂ) m).discr = 0}.ncard = m/3 ∧
    ((P (0:ℂ) m).discr = 0 ↔ m%3 = 2) ∧
    {q : ℝ | 0 < q ∧ (P (q:ℂ) m).discr = 0}.ncard = m/2 - m/3 - delta m := by
  obtain ⟨ht,hn,hz⟩ := event_counts m
  refine ⟨finite_heats m,?_,(num_sign m (· < 0)).trans hn,?_,?_⟩
  · exact (Set.ncard_eq_toFinset_card (heats m) (finite_heats m)).trans ht
  · simpa only [in_events,Complex.ofReal_zero] using hz
  · rw [num_sign m (0 < ·)]
    have h := signed_card (events m)
    simp only [hz,ht,hn] at h
    unfold delta
    omega

theorem running (n : ℕ) (q : ℝ) :
    (rootsR (2*q) 1 (n+2)).card +
      (if (P (q:ℂ) (n+2)).discr = 0 then 1 else 0) +
      2*{u : ℝ | u < q ∧ (P (u:ℂ) (n+2)).discr = 0}.ncard = n+2 := by
  rw [num_sign _ (· < q)]
  have h := conservation n q
  simp only [score,count,cut,Finset.sum_boole,in_events] at h
  split_ifs at * <;> omega

#check heat_census
#check running

#print axioms heat_census
#print axioms running
end CubicAppell.Census
