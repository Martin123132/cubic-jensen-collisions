import Place

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial
section
variable {K : Type} [CommRing K]

def raw (a b c d : K) : K[X] :=
  C (r0 a b c d) * X^15 +
  C (r1 a b c d) * X^14 +
  C (r2 a b c d) * X^13 +
  C (r3 a b c d) * X^12 +
  C (r4 a b c d) * X^11 +
  C (r5 a b c d) * X^10 +
  C (r6 a b c d) * X^9 +
  C (r7 a b c d) * X^8 +
  C (r8 a b c d) * X^7 +
  C (r9 a b c d) * X^6 +
  C (r10 a b c d) * X^5 +
  C (r11 a b c d) * X^4 +
  C (r12 a b c d) * X^3 +
  C (r13 a b c d) * X^2 +
  C (r14 a b c d) * X^1 +
  C (r15 a b c d) * X^0


def out (u a b c d : K) := (raw a b c d).comp (X + C u)
theorem mapRaw {B : Type} [CommRing B] (g : K →+* B) (a b c d : K) :
    (raw a b c d).map g = raw (g a) (g b) (g c) (g d) := by
  simp only [raw,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,map_X]
  simp only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,
    map_zero,map_one,map_mul,map_add,map_sub,map_pow,map_ofNat,map_neg]

theorem mapOut {B : Type} [CommRing B] (g : K →+* B) (u a b c d : K) :
    (out u a b c d).map g = out (g u) (g a) (g b) (g c) (g d) := by
  rw [out,map_comp,mapRaw,Polynomial.map_add,map_X,map_C];rfl

theorem mapF {B : Type} [CommRing B] (g : K →+* B) (u a b c d : K) :
    (F u a b c d).map g = F (g u) (g a) (g b) (g c) (g d) := by
  simp [F,map_ofNat]

theorem outFirst (u a b c d : K) : (out u a b c d).coeff 14 = 15*u := by
  simp only [out,raw,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [r0,r1,Nat.choose]
  ring

theorem diffRaw {p q : K[X]} (hp : p.natDegree ≤ 15) (hq : q.natDegree ≤ 15)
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


theorem transRaw (u a b c d A B E D : K) {k : ℕ} (hk : k < 15) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → (out u a b c d).coeff (15-j) = (out u A B E D).coeff (15-j)) ↔
    (∀ j : ℕ, 1 ≤ j → j ≤ k → (raw a b c d).coeff (15-j) = (raw A B E D).coeff (15-j)) := by
  have hd (a b c d : K) : (raw a b c d).natDegree ≤ 15 := by unfold raw; compute_degree!
  have ht (a b c d : K) : (raw a b c d).coeff 15 = 1 := by
    simp only [raw,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num [r0]
  have ho (a b c d : K) : (out u a b c d).natDegree ≤ 15 := by
    unfold out
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (hd ..) (show (X+C u).natDegree ≤ 1 by compute_degree!)).trans (by decide))
  have hy (a b c d : K) : (out u a b c d).coeff 15 = 1 := by
    simp only [out,raw,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
    norm_num [r0,Nat.choose]
  rw [diffRaw (ho ..) (ho ..) ((hy ..).trans (hy ..).symm) hk,
    diffRaw (hd ..) (hd ..) ((ht ..).trans (ht ..).symm) hk,out,out,← sub_comp]
  suffices ∀ p : K[X], (p.comp (X+C u)).natDegree = p.natDegree by rw [this]
  intro p
  have le (p : K[X]) (u : K) : (p.comp (X+C u)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (show (X+C u).natDegree ≤ 1 by compute_degree!)).trans (by simp))
  apply le_antisymm (le ..)
  have h := le (p.comp (X+C u)) (-u)
  rw [comp_assoc,add_comp,X_comp,C_comp,map_neg,add_assoc,neg_add_cancel,add_zero,comp_X] at h
  exact h

end

theorem actual {K : Type} [Field K] [CharZero K] (u a b c d : K) :
    record (F u a b c d) = out u a b c d := record_F ..
end S4
