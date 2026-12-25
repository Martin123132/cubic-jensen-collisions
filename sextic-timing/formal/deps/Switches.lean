import SwitchRows

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharZero K]

theorem first_impossible {b c d e D : K} (hn : b ≠ 0)
    (h5 : r5 1 b c d = r5 1 (-b) e D)
    (h6 : r6 1 b c d = r6 1 (-b) e D)
    (h7 : r7 1 b c d = r7 1 (-b) e D)
    (h8 : r8 1 b c d = r8 1 (-b) e D)
    (h9 : r9 1 b c d = r9 1 (-b) e D)
    (h10 : r10 1 b c d = r10 1 (-b) e D) : False := by
  obtain ⟨l,m,hc,he⟩ : ∃ l m, c = 5*(l+m) ∧ e = 5*(l-m) :=
    ⟨(c+e)/10,(c-e)/10,by ring,by ring⟩
  subst c e
  have hb : b = -20*l*m := by
    unfold r5 at h5
    linear_combination h5 / 360
  subst b
  have hl : l ≠ 0 := by intro h; apply hn; simp [h]
  have hm : m ≠ 0 := by intro h; apply hn; simp [h]
  obtain ⟨w, hw⟩ : ∃ w, d = D + 20*m*w :=
    ⟨(d-D)/(20*m), by field_simp; ring⟩
  have hD : D = rightD l m w := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 7200*m * (D-rightD l m w) = 0 from ?_)).resolve_left
      (by exact mul_ne_zero (by norm_num) hm)
    rw [hw] at h7
    unfold r7 at h7
    unfold rightD
    linear_combination h7
  have hd : d = leftD l m w := by rw [hw,hD]; unfold leftD rightD; ring
  rw [hd,hD] at h6 h8 h9 h10
  have z6 : G6 (50*l^3) (40*l*m^2) (10*l*w) = 0 := by
    have hz := first6 l m w
    rw [h6, sub_self, mul_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) (by norm_num))
  have z8 : G8 (50*l^3) (40*l*m^2) (10*l*w) = 0 := by
    have hz := first8 l m w
    rw [h8, sub_self, mul_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) (by norm_num))
  have z9 : G9 (50*l^3) (40*l*m^2) (10*l*w) = 0 := by
    have hz := first9 l m w
    rw [h9, sub_self, mul_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) (by norm_num))
  have z10 : G10 (50*l^3) (40*l*m^2) (10*l*w) = 0 := by
    have hz := first10 l m w
    rw [h10, sub_self, mul_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) (by norm_num))
  have bad := first_cert (50*l^3) (40*l*m^2) (10*l*w)
  rw [z6,z8,z9,z10] at bad
  norm_num at bad
  exact hl bad

theorem middle_impossible {b c d D : K} (hn : c ≠ 0)
    (h6 : r6 1 b c d = r6 1 b (-c) D)
    (h7 : r7 1 b c d = r7 1 b (-c) D)
    (h8 : r8 1 b c d = r8 1 b (-c) D)
    (h9 : r9 1 b c d = r9 1 b (-c) D)
    (h10 : r10 1 b c d = r10 1 b (-c) D) : False := by
  obtain ⟨w, hw⟩ : ∃ w, d = D + 4*c*w :=
    ⟨(d-D)/(4*c), by field_simp; ring⟩
  have hD : D = midD b (-c) w := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 1440*c * (D-midD b (-c) w) = 0 from ?_)).resolve_left
      (by exact mul_ne_zero (by norm_num) hn)
    rw [hw] at h7
    unfold r7 at h7
    unfold midD
    linear_combination h7
  have hd : d = midD b c w := by rw [hw,hD]; unfold midD; ring
  rw [hd,hD] at h6 h8 h9 h10
  have z6 : M6 b (4*w) (c^2) = 0 := by
    have hz := middle6 b c w
    rw [h6, sub_self] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hn (by norm_num))
  have z8 : M8 b (4*w) (c^2) = 0 := by
    have hz := middle8 b c w
    rw [h8, sub_self] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hn (by norm_num))
  have z9 : M9 b (4*w) (c^2) = 0 := by
    have hz := middle9 b c w
    rw [h9, sub_self] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hn (by norm_num))
  have z10 : M10 b (4*w) (c^2) = 0 := by
    have hz := middle10 b c w
    rw [h10, sub_self] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hn (by norm_num))
  have bad := middle_cert b (4*w) (c^2)
  rw [z6,z8,z9,z10] at bad
  norm_num at bad

end Sextic
