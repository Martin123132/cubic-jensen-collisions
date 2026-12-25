import Place

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [pl : Place f]

include f pl

theorem choose1 (x1 : R) :
    ∃ T : R, T ∣ x1 ∧ (x1 = T) := by
  exact ⟨x1,dvd_refl _,rfl⟩

theorem choose2 (x1 x2 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ (x1 = T ∨ x2 = T) := by
  obtain ⟨t,d1,g⟩ := choose1 f x1
  rcases Place.total (f:=f) t x2 with h|h
  · exact ⟨t,d1,h,by tauto⟩
  · exact ⟨x2,h.trans d1,dvd_refl _,by tauto⟩

theorem choose3 (x1 x2 x3 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ (x1 = T ∨ x2 = T ∨ x3 = T) := by
  obtain ⟨t,d1,d2,g⟩ := choose2 f x1 x2
  rcases Place.total (f:=f) t x3 with h|h
  · exact ⟨t,d1,d2,h,by tauto⟩
  · exact ⟨x3,h.trans d1,h.trans d2,dvd_refl _,by tauto⟩

theorem choose4 (x1 x2 x3 x4 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ T ∣ x4 ∧ (x1 = T ∨ x2 = T ∨ x3 = T ∨ x4 = T) := by
  obtain ⟨t,d1,d2,d3,g⟩ := choose3 f x1 x2 x3
  rcases Place.total (f:=f) t x4 with h|h
  · exact ⟨t,d1,d2,d3,h,by tauto⟩
  · exact ⟨x4,h.trans d1,h.trans d2,h.trans d3,dvd_refl _,by tauto⟩

theorem choose5 (x1 x2 x3 x4 x5 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ T ∣ x4 ∧ T ∣ x5 ∧ (x1 = T ∨ x2 = T ∨ x3 = T ∨ x4 = T ∨ x5 = T) := by
  obtain ⟨t,d1,d2,d3,d4,g⟩ := choose4 f x1 x2 x3 x4
  rcases Place.total (f:=f) t x5 with h|h
  · exact ⟨t,d1,d2,d3,d4,h,by tauto⟩
  · exact ⟨x5,h.trans d1,h.trans d2,h.trans d3,h.trans d4,dvd_refl _,by tauto⟩

theorem choose6 (x1 x2 x3 x4 x5 x6 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ T ∣ x4 ∧ T ∣ x5 ∧ T ∣ x6 ∧ (x1 = T ∨ x2 = T ∨ x3 = T ∨ x4 = T ∨ x5 = T ∨ x6 = T) := by
  obtain ⟨t,d1,d2,d3,d4,d5,g⟩ := choose5 f x1 x2 x3 x4 x5
  rcases Place.total (f:=f) t x6 with h|h
  · exact ⟨t,d1,d2,d3,d4,d5,h,by tauto⟩
  · exact ⟨x6,h.trans d1,h.trans d2,h.trans d3,h.trans d4,h.trans d5,dvd_refl _,by tauto⟩
end S4
