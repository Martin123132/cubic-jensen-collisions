import Heat

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharZero K]

def Matches (k : ℕ) (p q : K[X]) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → (record p).coeff (15-j) = (record q).coeff (15-j)

omit [CharZero K] in
theorem Matches.shorten {i k : ℕ} {p q : K[X]} (h : Matches k p q) (he : i ≤ k) :
    Matches i p q := fun j a b => h j a (b.trans he)

variable (t a b c d : K)
lemma heat_degree : (record (F t a b c d)).natDegree ≤ 15 := by
  rw [record_F, natDegree_comp, natDegree_X_add_C, mul_one]
  unfold rho
  compute_degree!

set_option linter.unusedSimpArgs false
lemma heat_top : (record (F t a b c d)).coeff 15 = 1 := by
  rw [record_F]
  simp only [rho,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add, coeff_C_mul,coeff_X_add_C_pow]
  norm_num [r0,Nat.choose]

lemma heat_first : (record (F t a b c d)).coeff 14 = 15*t := by
  rw [record_F]
  simp only [rho,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [r0,r1,Nat.choose]
  ring

lemma record_monic {p : K[X]} (hp : Sext p) : (record p).Monic ∧ (record p).natDegree = 15 := by
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 15 (heat_degree ..) (heat_top ..),
    natDegree_eq_of_le_of_coeff_ne_zero (heat_degree ..) (by rw [heat_top]; exact one_ne_zero)⟩

lemma same_heat {s A B E D : K} {k : ℕ} (hk : 1 ≤ k)
    (h : Matches k (F t a b c d) (F s A B E D)) : s = t := by
  have hc := h 1 le_rfl hk
  change (record (F t a b c d)).coeff 14 = (record (F s A B E D)).coeff 14 at hc
  rw [heat_first, heat_first] at hc
  exact mul_left_cancel₀ (by norm_num : (15 : K) ≠ 0) hc.symm

omit [CharZero K] in
lemma diff_iff {p q : K[X]} (hp : p.natDegree ≤ 15) (hq : q.natDegree ≤ 15)
    (ht : p.coeff 15 = q.coeff 15) {k : ℕ} (hk : k < 15) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → p.coeff (15-j) = q.coeff (15-j)) ↔
      (p-q).natDegree + k < 15 := by
  constructor
  · intro h
    have bound := natDegree_sub_le p q
    by_contra! hn
    have hh : p.coeff (p-q).natDegree = q.coeff (p-q).natDegree := by
      by_cases he : (p-q).natDegree = 15
      · rw [he]; exact ht
      have v := h (15-(p-q).natDegree) (by omega) (by omega)
      rwa [show 15-(15-(p-q).natDegree) = (p-q).natDegree by omega] at v
    have hz : (p-q).leadingCoeff = 0 := by rw [leadingCoeff,coeff_sub,hh,sub_self]
    rw [leadingCoeff_eq_zero.mp hz,natDegree_zero] at hn
    omega
  · intro h j _ hj
    have hz : (p-q).coeff (15-j) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rwa [coeff_sub, sub_eq_zero] at hz

lemma move_iff (A B E D : K) {k : ℕ} (hk : k < 15) :
    Matches k (F t a b c d) (F t A B E D) ↔
    (∀ j : ℕ, 1 ≤ j → j ≤ k → (rho a b c d).coeff (15-j) = (rho A B E D).coeff (15-j)) := by
  unfold Matches
  have hd (a b c d : K) : (rho a b c d).natDegree ≤ 15 := by unfold rho; compute_degree!
  have ht (a b c d : K) : (rho a b c d).coeff 15 = 1 := by
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num [r0]
  rw [diff_iff (heat_degree ..) (heat_degree ..) ((heat_top ..).trans (heat_top ..).symm) hk,
    diff_iff (hd ..) (hd ..) ((ht ..).trans (ht ..).symm) hk,
    record_F, record_F, ← sub_comp, natDegree_comp, natDegree_X_add_C, mul_one]

end Sextic
