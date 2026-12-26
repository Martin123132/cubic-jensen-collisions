import Switches

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K]


structure Ten (a b c d A B E D : K) : Prop where
  h3 : r3 a b c d = r3 A B E D
  h4 : r4 a b c d = r4 A B E D
  h5 : r5 a b c d = r5 A B E D
  h6 : r6 a b c d = r6 A B E D
  h7 : r7 a b c d = r7 A B E D
  h8 : r8 a b c d = r8 A B E D
  h9 : r9 a b c d = r9 A B E D
  h10 : r10 a b c d = r10 A B E D

variable [CharZero K]

lemma last_switch {b c d : K} (hd : d ≠ 0) (h : Ten 1 b c d 1 b c (-d)) :
    b = 0 ∧ c = 0 ∧ d^2 = -21 := by
  have h7 : b^2 + 2*c = 0 := by
    apply (mul_eq_zero.mp (show 720*d * (b^2 + 2*c) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hd)
    have h' := h.h7
    unfold r7 at h'
    linear_combination h'
  have h8 : 7*b - 2*c^2 = 0 := by
    apply (mul_eq_zero.mp (show -720*d * (7*b - 2*c^2) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hd)
    have h' := h.h8
    unfold r8 at h'
    linear_combination h'
  have h10 : 13*b^2 - 18*b*c^2 + 20*c = 0 := by
    apply (mul_eq_zero.mp (show 720*d * (13*b^2 - 18*b*c^2 + 20*c) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hd)
    have h' := h.h10
    unfold r10 at h'
    linear_combination h'
  have hb : b^2 = 0 := by linear_combination (10*h7 + 9*b*h8 - h10)/60
  have hc : c = 0 := by linear_combination (h7-hb)/2
  have h0 : b = 0 := sq_eq_zero_iff.mp hb
  subst b c
  refine ⟨rfl,rfl,?_⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 160*d * (d^2 - -21) = 0 from ?_)).resolve_left
    (mul_ne_zero (by norm_num) hd)
  have h' := h.h9
  unfold r9 at h'
  linear_combination h'

theorem normalized {b c d B E D : K} (h : Ten 1 b c d 1 B E D) :
    (B = b ∧ E = c ∧ D = d) ∨
    (b = 0 ∧ c = 0 ∧ B = 0 ∧ E = 0 ∧ D = -d ∧ d^2 = -21) := by
  have hB : B = b := by
    have h4 := h.h4
    unfold r4 at h4
    have hsq : B^2 = b^2 := by linear_combination h4/45
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hb | hb
    · exact hb
    subst B
    by_cases h0 : b = 0
    · simp [h0]
    exact (first_impossible h0 h.h5 h.h6 h.h7 h.h8 h.h9 h.h10).elim
  subst B
  have hE : E = c := by
    have h5 := h.h5
    unfold r5 at h5
    have hsq : E^2 = c^2 := by linear_combination -h5/72
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact he
    subst E
    by_cases h0 : c = 0
    · simp [h0]
    exact (middle_impossible h0 h.h6 h.h7 h.h8 h.h9 h.h10).elim
  subst E
  have h6 := h.h6
  unfold r6 at h6
  have hsq : D^2 = d^2 := by linear_combination h6/60
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact .inl ⟨rfl,rfl,he⟩
  subst D
  by_cases h0 : d = 0
  · left; simp [h0]
  obtain ⟨hb,hc,hd⟩ := last_switch h0 h
  exact .inr ⟨hb,hc,hb,hc,rfl,hd⟩

omit [CharZero K] in
lemma from_sq_cube {x y : K} (h : x^2 = y^2) (g : x^3 = y^3) : x = y := by
  by_cases hx : x = 0
  · subst x
    rw [zero_pow (by decide)] at h
    exact (sq_eq_zero_iff.mp h.symm).symm
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination g - y*h

lemma zero_lane {b c d B E D : K} (h : Ten 0 b c d 0 B E D) :
    B = b ∧ (E = c ∨ E = -c) ∧ D = d := by
  obtain ⟨_,h4,h5,h6,h7,h8,h9,_⟩ := h
  unfold r4 at h4
  unfold r5 at h5
  unfold r6 at h6
  unfold r7 at h7
  have hb : B^2 = b^2 := by linear_combination h4/45
  have hc : E^2 = c^2 := by linear_combination -h5/72
  have hd : D = d := by
    by_cases h0 : b = 0
    · subst b
      have hB : B = 0 := sq_eq_zero_iff.mp (by simpa using hb)
      subst B
      by_cases hz : c = 0
      · subst c
        have he : E = 0 := sq_eq_zero_iff.mp (by simpa using hc)
        subst E
        unfold r9 at h9
        exact from_sq_cube (by linear_combination h6/60) (by linear_combination -h9/80)
      unfold r8 at h8
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      linear_combination -h8/720 - D*hc
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination -h7/360 - D*hb
  subst D
  exact ⟨from_sq_cube hb (by linear_combination h6/90), sq_eq_sq_iff_eq_or_eq_neg.mp hc, rfl⟩

end Sextic
