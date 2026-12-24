import Match

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]


def model (x w v : K) : K :=
  x^15 + 20*w^3*x^12 + 1300*w^6*x^9 + 18000*w^9*x^6 +
    (164880-118560*v)*w^12*x^3 - (998784+4992*v)*w^15

section
variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
lemma rho_pair (l v : L) (hv : v^2 = -21) :
    rho (l^3) 0 0 (l^6*v) = model X (C l^2) (C v) := by
  have h : C v^2 = (-21 : L[X]) := by rw [← map_pow,hv,map_neg,C_ofNat]
  simp only [rho, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, model,
    map_zero,map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_ofNat]
  linear_combination
    (-60*C l^12*X^9 + (80*C v-840)*C l^18*X^6 +
      (420*C v^2+5920*C v-7980)*C l^24*X^3 +
      (288*C v^3-2400*C v^2+32*C v+47520)*C l^30) * h

lemma pair_record (t l v : L) (hv : v^2 = -21) :
    record (F t (l^3) 0 0 (l^6*v)) = model (X+C t) (C l^2) (C v) := by
  rw [record_F, rho_pair _ _ hv]
  unfold model
  simp only [add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,ofNat_comp]
  norm_num

theorem exceptional_records {p q : L[X]} (h : Exceptional p q) :
    ∃ t l v : L, l ≠ 0 ∧ v^2 = -21 ∧
      record p = model (X+C t) (C l^2) (C v) ∧
      record q = model (X+C t) (C l^2) (C (-v)) := by
  obtain ⟨t,l,v,hl,hv,rfl,hq⟩ := h
  refine ⟨t,l,v,hl,hv,pair_record t l v hv,?_⟩
  have hm := pair_record t l (-v) (by rw [neg_sq,hv])
  rw [mul_neg] at hm
  rcases hq with rfl | rfl
  · exact hm
  rw [← hm, record_F,record_F]
  have hf := rho_flip (l^3) 0 0 (-(l^6*v))
  rw [neg_zero] at hf
  rw [hf]

theorem exceptional_gap {p q : L[X]} (h : Exceptional p q) :
    (record p - record q).natDegree = 3 := by
  obtain ⟨t,l,v,hl,hv,hp,hq⟩ := exceptional_records h
  have hn : v ≠ 0 := by intro he; rw [he] at hv; norm_num at hv
  have e : record p - record q =
      C (-237120*v*l^24) * (X+C t)^3 + C (-9984*v*l^30) := by
    rw [hp,hq]
    simp only [model,map_mul,map_neg,map_pow,map_ofNat]
    ring
  rw [e]
  have hh : -237120*v*l^24 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hl)
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree!
  · simp only [coeff_add,coeff_C_mul,coeff_X_add_C_pow,coeff_C]
    simpa using hh

lemma matches_gap {p q : L[X]} (hp : Sext p) (hq : Sext q) {k : ℕ} (hk : k < 15) :
    Matches k p q ↔ (record p - record q).natDegree + k < 15 := by
  obtain ⟨hm,hd⟩ := record_monic hp
  obtain ⟨hm',hd'⟩ := record_monic hq
  apply diff_iff hd.le hd'.le _ hk
  rw [← hd,hm.coeff_natDegree,hd,← hd',hm'.coeff_natDegree]

theorem exception_exact {p q : L[X]} (hp : Sext p) (hq : Sext q) (h : Exceptional p q) :
    Matches 11 p q ∧ ¬ Matches 12 p q := by
  rw [matches_gap hp hq (by decide), matches_gap hp hq (by decide), exceptional_gap h]
  decide

theorem sharp_upper {p q : L[X]} (roots : ∀ a : L, ∃ l, l^3 = a)
    (hp : Sext p) (hq : Sext q) (h : Matches 12 p q) : Mirrors p q := by
  rcases classify roots hp hq (h.shorten (by decide)) with hm | he
  · exact hm
  exact ((exception_exact hp hq he).2 h).elim

end
end Sextic
