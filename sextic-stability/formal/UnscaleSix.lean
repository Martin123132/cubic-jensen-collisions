import NormSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {a b c d A B C D δ z : R} {m : ℕ}

theorem scale3 (z a b c d : R) :
    r3 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^6*r3 a b c d := by unfold r3;ring
theorem scale4 (z a b c d : R) :
    r4 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^8*r4 a b c d := by unfold r4;ring
theorem scale5 (z a b c d : R) :
    r5 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^10*r5 a b c d := by unfold r5;ring
theorem scale6 (z a b c d : R) :
    r6 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^12*r6 a b c d := by unfold r6;ring
theorem scale7 (z a b c d : R) :
    r7 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^14*r7 a b c d := by unfold r7;ring
theorem scale8 (z a b c d : R) :
    r8 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^16*r8 a b c d := by unfold r8;ring
theorem scale9 (z a b c d : R) :
    r9 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^18*r9 a b c d := by unfold r9;ring
theorem scale10 (z a b c d : R) :
    r10 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^20*r10 a b c d := by unfold r10;ring
theorem scale11 (z a b c d : R) :
    r11 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^22*r11 a b c d := by unfold r11;ring
theorem scale12 (z a b c d : R) :
    r12 (z^3*a) (z^4*b) (z^5*c) (z^6*d) = z^24*r12 a b c d := by unfold r12;ring

theorem unscaleSix (roots : ∀ x : K, ∃ y, y^3 = x)
    (dn : δ ≠ 0)
    (norm : f a ≠ 0 ∨ f b ≠ 0 ∨ f c ≠ 0 ∨ f d ≠ 0 ∨
          f A ≠ 0 ∨ f B ≠ 0 ∨ f C ≠ 0 ∨ f D ≠ 0)
    (base : m = 5 ∨ m = 9)
    (h3 : Tiny f (δ^m) (r3 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r3 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h4 : Tiny f (δ^m) (r4 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r4 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h5 : Tiny f (δ^m) (r5 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r5 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h6 : Tiny f (δ^m) (r6 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r6 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h7 : Tiny f (δ^m) (r7 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r7 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h8 : Tiny f (δ^m) (r8 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r8 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h9 : Tiny f (δ^m) (r9 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r9 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h10 : Tiny f (δ^m) (r10 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r10 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h11 : m = 9 ∨ Tiny f (δ^m) (r11 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r11 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))
    (h12 : (¬ ∃ v : K, v^2 = -21) ∨ (m = 5 ∧ Tiny f (δ^m) (r12 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r12 (z^3*A) (z^4*B) (z^5*C) (z^6*D)))) :
    (Tiny f δ (z^3*a-z^3*A) ∧ Tiny f δ (z^5*c-z^5*C) ∨ Tiny f δ (z^3*a+z^3*A) ∧ Tiny f δ (z^5*c+z^5*C)) ∧
    Tiny f δ (z^4*b-z^4*B) ∧ Tiny f δ (z^6*d-z^6*D) := by
  have m2 : 2 ≤ m := by omega
  by_cases dv : z^4 ∣ δ
  · obtain ⟨s,rfl⟩ := dv
    have sn := right_ne_zero_of_mul dn
    have zn : z ≠ 0 := by rintro rfl; simp at dn
    rw [scale3,scale3,← mul_sub] at h3
    rw [scale4,scale4,← mul_sub] at h4
    rw [scale5,scale5,← mul_sub] at h5
    rw [scale6,scale6,← mul_sub] at h6
    rw [scale7,scale7,← mul_sub] at h7
    rw [scale8,scale8,← mul_sub] at h8
    rw [scale9,scale9,← mul_sub] at h9
    rw [scale10,scale10,← mul_sub] at h10
    have aa : Tiny f (z^2*s^2) (a^2-A^2) := by
      rw [show r3 a b c d-r3 A B C D = 20*(a^2-A^2) by unfold r3;ring] at h3
      have g := h3.weaken (show z^6*(z^2*s^2) ∣ (z^4*s)^m by
        rw [show z^6*(z^2*s^2)=(z^4*s)^2 by ring]
        exact pow_dvd_pow _ m2)
      exact (g.cancel (pow_ne_zero _ zn)).of_unit (by norm_num [map_ofNat])
    have last : (¬ ∃ v : K, v^2 = -21) ∨ Tiny f (s^5) (z^4*(r12 a b c d-r12 A B C D)) := by
      rcases h12 with h|⟨rfl,h⟩
      · exact Or.inl h
      rw [scale12,scale12,← mul_sub,show (z^4*s)^5=z^20*s^5 by ring,
        show z^24=z^20*z^4 by ring,mul_assoc] at h
      exact Or.inr (h.cancel (pow_ne_zero _ zn))
    have near : ∃ t, Near f s t (a^2) b (c^2) (a*c) d (A^2) B (C^2) (A*C) D := by
      rcases base with rfl|rfl
      · refine ⟨z,?_⟩
        constructor
        · rw [g3_eq,g3_eq]
          exact (h3.weaken (show z^6*(z^4*s^5) ∣ (z^4*s)^5 from
            ⟨z^10*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g4_eq,g4_eq]
          exact (h4.weaken (show z^8*(z^4*s^5) ∣ (z^4*s)^5 from
            ⟨z^8*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g5_eq,g5_eq]
          exact (h5.weaken (show z^10*(z^4*s^5) ∣ (z^4*s)^5 from
            ⟨z^6*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g6_eq,g6_eq]
          exact (h6.weaken (show z^12*(z^4*s^5) ∣ (z^4*s)^5 from
            ⟨z^4*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g7_eq,g7_eq]
          exact (h7.weaken (show z^14*(s^5) ∣ (z^4*s)^5 from
            ⟨z^6*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g8_eq,g8_eq]
          exact (h8.weaken (show z^16*(s^5) ∣ (z^4*s)^5 from
            ⟨z^4*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g9_eq,g9_eq]
          exact (h9.weaken (show z^18*(z^2*s^5) ∣ (z^4*s)^5 from
            ⟨z^0*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g10_eq,g10_eq]
          exact (h10.weaken (show z^20*(s^5) ∣ (z^4*s)^5 from
            ⟨z^0*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · have h := h11.resolve_left (by decide)
          rw [scale11,scale11,← mul_sub,show (z^4*s)^5=z^20*s^5 by ring,
            show z^22=z^20*z^2 by ring,mul_assoc] at h
          rw [g11_eq,g11_eq];exact Or.inr (h.cancel (pow_ne_zero _ zn))
      · refine ⟨s,?_⟩
        constructor
        · rw [g3_eq,g3_eq]
          exact (h3.weaken (show z^6*(s^4*s^5) ∣ (z^4*s)^9 from
            ⟨z^30*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g4_eq,g4_eq]
          exact (h4.weaken (show z^8*(s^4*s^5) ∣ (z^4*s)^9 from
            ⟨z^28*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g5_eq,g5_eq]
          exact (h5.weaken (show z^10*(s^4*s^5) ∣ (z^4*s)^9 from
            ⟨z^26*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g6_eq,g6_eq]
          exact (h6.weaken (show z^12*(s^4*s^5) ∣ (z^4*s)^9 from
            ⟨z^24*s^0,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g7_eq,g7_eq]
          exact (h7.weaken (show z^14*(s^5) ∣ (z^4*s)^9 from
            ⟨z^22*s^4,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g8_eq,g8_eq]
          exact (h8.weaken (show z^16*(s^5) ∣ (z^4*s)^9 from
            ⟨z^20*s^4,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g9_eq,g9_eq]
          exact (h9.weaken (show z^18*(s^2*s^5) ∣ (z^4*s)^9 from
            ⟨z^18*s^2,by ring⟩)).cancel (pow_ne_zero _ zn)
        · rw [g10_eq,g10_eq]
          exact (h10.weaken (show z^20*(s^5) ∣ (z^4*s)^9 from
            ⟨z^16*s^4,by ring⟩)).cancel (pow_ne_zero _ zn)
        · exact Or.inl rfl
    obtain ⟨t,ht⟩ := near
    obtain ⟨u,x,y⟩ := normSix f roots sn zn norm aa ht last
    refine ⟨?_,?_,?_⟩
    · rcases u with ⟨i,j⟩|⟨i,j⟩
      · left; constructor
        · convert i.mul (dvd_refl (z^3)) using 1 <;> ring
        · convert j.mul (dvd_refl (z^4)) using 1 <;> ring
      · right; constructor
        · convert i.mul (dvd_refl (z^3)) using 1 <;> ring
        · convert j.mul (dvd_refl (z^4)) using 1 <;> ring
    · convert x.mul (dvd_refl (z^4)) using 1 <;> ring
    · convert y.mul (dvd_refl (z^4)) using 1 <;> ring
  have h := not_dvd_tiny f dv
  rw [show r3 (z^3*a) (z^4*b) (z^5*c) (z^6*d) - r3 (z^3*A) (z^4*B) (z^5*C) (z^6*D) =
    20*((z^3*a-z^3*A)*(z^3*a+z^3*A)) by unfold r3;ring] at h3
  have ha := splitSmall f dn ((h3.of_unit (by norm_num [map_ofNat])).weaken (pow_dvd_pow _ m2))
  refine ⟨?_,?_,?_⟩
  · rcases ha with u|u
    · exact Or.inl ⟨u,by convert h.times (z*(c-C)) using 1;ring⟩
    exact Or.inr ⟨u,by convert h.times (z*(c+C)) using 1;ring⟩
  · convert h.times (b-B) using 1;ring
  · convert h.times (z^2*(d-D)) using 1;ring
end S4
