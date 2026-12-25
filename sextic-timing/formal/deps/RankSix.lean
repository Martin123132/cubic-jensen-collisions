import Secants

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


variable {K : Type} [Field K] [CharZero K] {A b C E d Z u Q V W : K}

theorem rankSix (nz : A ≠ 0 ∨ b ≠ 0 ∨ C ≠ 0 ∨ d ≠ 0)
    (rel : E^2 = A*C) (dif : 2*E*V = A*Q + C*Z)
    (j3 : J3 A b C E d Z u Q V W 0 = 0)
    (j4 : J4 A b C E d Z u Q V W 0 = 0)
    (j5 : J5 A b C E d Z u Q V W 0 = 0)
    (j6 : J6 A b C E d Z u Q V W 0 = 0)
    (j7 : J7 A b C E d Z u Q V W 0 = 0)
    (j8 : J8 A b C E d Z u Q V W 0 = 0)
    (j9 : J9 A b C E d Z u Q V W 0 = 0)
    (j10 : J10 A b C E d Z u Q V W 0 = 0) :
    Z = 0 ∧ Q = 0 ∧ V = 0 ∧ W = 0 ∧
      (u = 0 ∨ (A = 0 ∧ b = 0 ∧ E = 0 ∧ d = 0 ∧ C ≠ 0)) := by
  simp only [J3, J4, J5, J6, J7, J8, J9, J10, zero_pow (by decide : (2:ℕ) ≠ 0), zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_mul, mul_zero, sub_zero, add_zero] at *
  have hz : Z = 0 := by linear_combination j3 / 20
  subst Z
  by_cases hb : b = 0
  · subst b
    by_cases ha : A = 0
    · subst A
      have he : E = 0 := by simpa using rel
      subst E
      have hq : Q = 0 := by linear_combination j5 / 72
      subst Q
      by_cases hd : d = 0
      · subst d
        have hc : C ≠ 0 := by simpa using nz
        have hw : W = 0 := (mul_eq_zero.mp (show C*W = 0 by linear_combination j8/720)).resolve_left hc
        have hv : V = 0 := (mul_eq_zero.mp (show C*V = 0 by linear_combination -j9/2880)).resolve_left hc
        exact ⟨rfl,rfl,hv,hw,Or.inr ⟨rfl,rfl,rfl,rfl,hc⟩⟩
      have hw : W = 0 := (mul_eq_zero.mp (show d*W = 0 by linear_combination -j6/120)).resolve_left hd
      subst W
      have hv : V = 0 := (mul_eq_zero.mp (show d*V = 0 by linear_combination j7/720)).resolve_left hd
      have hu : u = 0 := (mul_eq_zero.mp (show d^2*u = 0 by linear_combination j8/540)).resolve_left (pow_ne_zero _ hd)
      exact ⟨rfl,rfl,hv,rfl,Or.inl hu⟩
    by_cases he : E = 0
    · subst E
      have hq : Q = 0 := (mul_eq_zero.mp (show A*Q = 0 by linear_combination -dif)).resolve_left ha
      subst Q
      have hc : C = 0 := (mul_eq_zero.mp (show A*C = 0 by linear_combination -rel)).resolve_left ha
      subst C
      have hu : u = 0 := (mul_eq_zero.mp (show A*u = 0 by linear_combination j5/180)).resolve_left ha
      subst u
      have hw : W = 0 := (mul_eq_zero.mp (show A^2*W = 0 by
        linear_combination j9/1680 + (d/840-A/120)*j6)).resolve_left (pow_ne_zero _ ha)
      have hv : V = 0 := (mul_eq_zero.mp (show A^2*V = 0 by
        linear_combination -j10/8640 + (A/1440+d/2160)*j7)).resolve_left (pow_ne_zero _ ha)
      exact ⟨rfl,rfl,hv,hw,Or.inl rfl⟩
    have q : Q = 2*E*V/A := by apply (eq_div_iff ha).2; linear_combination -dif
    have y : u = -4*E*V/(5*A^2) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))).2
      linear_combination A/36*j5 + 2*dif
    have w : W = -(A+d)*V/E := by apply (eq_div_iff he).2; linear_combination j7/720
    have h : C = E^2/A := by apply (eq_div_iff ha).2; linear_combination -rel
    rw [q,y,w,h] at j8 j9
    rw [y,w] at j6
    field_simp at j6 j8 j9
    by_cases hv : V = 0
    · subst V
      simp [q,y,w]
    exfalso
    have l : 5*A^3*d + 5*A^2*d^2 + 24*E^3 = 0 := (mul_eq_zero.mp
      (show (5*A^3*d + 5*A^2*d^2 + 24*E^3)*V = 0 by linear_combination j6/120)).resolve_right hv
    have m : (d-5*A)*(3*d-4*A) = 0 := (mul_eq_zero.mp
      (show E^2*V*((d-5*A)*(3*d-4*A)) = 0 by linear_combination -j8/720)).resolve_left
        (mul_ne_zero (pow_ne_zero _ he) hv)
    have n : 35*A^5 - 30*A^3*d^2 + 5*A^2*d^3 + 384*A*E^3 - 84*E^3*d = 0 :=
      (mul_eq_zero.mp (show A*V*(35*A^5 - 30*A^3*d^2 + 5*A^2*d^3 + 384*A*E^3 - 84*E^3*d) = 0 by
        linear_combination -j9/240)).resolve_left (mul_ne_zero ha hv)
    apply pow_ne_zero 5 ha
    rcases mul_eq_zero.mp m with hm|hm
    · rw [sub_eq_zero.mp hm] at n l
      linear_combination n/135 + A*l/90
    rw [show d = 4*A/3 by linear_combination hm/3] at n l
    linear_combination -9*n/1645 + 102*A*l/1645
  have hu : u = 0 := (mul_eq_zero.mp (show b*u = 0 by linear_combination -j4/90)).resolve_left hb
  subst u
  have hq : Q = 0 := by linear_combination j5/72
  subst Q
  by_cases hw : W = 0
  · subst W
    have hv : V = 0 := (mul_eq_zero.mp (show b*V = 0 by linear_combination -j6/720)).resolve_left hb
    exact ⟨rfl,rfl,hv,rfl,Or.inl rfl⟩
  exfalso
  by_cases he : E = 0
  · subst E
    have l : -A*d+3*b^3-d^2 = 0 := (mul_eq_zero.mp
      (show (-A*d+3*b^3-d^2)*W = 0 by linear_combination b/120*j7 + (A+d)/120*j6)).resolve_right hw
    have m : -7*A*b+2*C+5*b*d = 0 := (mul_eq_zero.mp
      (show (-7*A*b+2*C+5*b*d)*W = 0 by linear_combination j8/360 - b/60*j6)).resolve_right hw
    have n : 14*A^2*b-31*A*b*d+4*C*d-12*b^4+9*b*d^2 = 0 := (mul_eq_zero.mp
      (show (14*A^2*b-31*A*b*d+4*C*d-12*b^4+9*b*d^2)*W = 0 by
        linear_combination b/120*j9 + (17*A*b/120-C/30-7*b*d/120)*j6)).resolve_right hw
    apply pow_ne_zero 4 hb
    rcases mul_eq_zero.mp (show A*C = 0 by linear_combination -rel) with ha|hc
    · subst A; linear_combination (-n + 2*d*m + b*l)/15
    subst C
    have hd : d = 7*A/5 := by
      apply mul_left_cancel₀ hb
      linear_combination m/5
    rw [hd] at n l
    linear_combination -2*n/45 + 7*b*l/45
  have hv : V = 0 := (mul_eq_zero.mp (show E*V = 0 by linear_combination dif/2)).resolve_left he
  subst V
  have hd : d = 0 := (mul_eq_zero.mp (show d*W = 0 by linear_combination -j6/120)).resolve_right hw
  subst d
  have hc : -7*A*b+2*C = 0 := (mul_eq_zero.mp
    (show (-7*A*b+2*C)*W = 0 by linear_combination j8/360)).resolve_right hw
  have he' : 2*E+b^2 = 0 := (mul_eq_zero.mp
    (show (2*E+b^2)*W = 0 by linear_combination j7/360)).resolve_right hw
  have ha : A*b = 0 := (mul_eq_zero.mp (show b*(A*b) = 0 by
    apply mul_right_cancel₀ hw
    linear_combination -j10/21600 + A*W/6*he' - 3*b*W/20*hc)).resolve_left hb
  have hc' : C = 0 := by linear_combination hc/2 + 7*ha/2
  subst C
  exact he (by simpa using rel)
end S4
