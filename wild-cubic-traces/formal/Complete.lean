import Cutoff

noncomputable section
namespace WildTrace
variable {p t s L : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]

/-- Opposite labels lie in the same cube class but are distinct for every
allowed prime. This witnesses necessity at all smaller precisions. -/
theorem witness (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) :
    ∃ a b : ℤ_[p]ˣ, label a = 1 ∧ label b = -1 ∧
      ¬Nonempty (extension t a ≃ₐ[K] extension t b) ∧
      (same t s a b ↔ s < 2*t+2) := by
  obtain ⟨a,ha⟩ := label_onto (1 : (ZMod p)ˣ)
  obtain ⟨b,hb⟩ := label_onto (-1 : (ZMod p)ˣ)
  have h : label a ≠ label b := by
    rw [ha,hb]
    intro eq
    have h2 : (↑(2:ℕ) : ZMod p) = 0 := by
      have he : (1 : ZMod p) = -1 := congrArg Units.val eq
      rw [Nat.cast_ofNat,one_add_one_eq_two.symm,← eq_neg_iff_add_eq_zero]
      exact he
    exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h2))
  have hc : label a / label b ∈ cubes p := by
    rw [ha,hb]
    refine ⟨-1,?_⟩
    rw [powMonoidHom_apply]
    simp [pow_succ]
  refine ⟨a,b,ha,hb,mt (fields_iff hp ht _ _).mp h,?_⟩
  have hh := pairwise hp ht hs h
  simp only [hc,↓reduceIte] at hh
  exact not_iff_not.mp (by rwa [not_lt])

theorem first_complete (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) :
    (∀ a b : ℤ_[p]ˣ, same t s a b ↔ Nonempty (extension t a ≃ₐ[ℚ_[p]] extension t b)) ↔
      2*t+2 ≤ s := by
  refine ⟨?_,fun h a b => detects_fields hp ht h a b⟩
  intro h
  obtain ⟨a,b,_,_,hne,he⟩ := witness hp ht hs
  exact le_of_not_gt (fun hlt => hne ((h a b).mp (he.mpr hlt)))

/-- All four rows of the cubic trace precision table. -/
theorem complete (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) :
    (∀ a : ℤ_[p]ˣ, (∀ z, graph t s a z 0) ↔ s ≤ t) ∧
    (∀ a b : ℤ_[p]ˣ, same t s a b ↔ criterion t s (label a : ZMod p) (label b : ZMod p)) ∧
    Nat.card (Quotient (orbits p t s)) = number p t s ∧
    ((∀ a b : ℤ_[p]ˣ, same t s a b ↔ Nonempty (extension t a ≃ₐ[K] extension t b)) ↔
      2*t+2 ≤ s) :=
  ⟨field_vanishes hp ht hs, field_law hp ht hs, class_count hp ht hs, first_complete hp ht hs⟩

end WildTrace
