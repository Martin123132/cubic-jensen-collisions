import Recovery

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000

/-- The matching partner, if inequivalent to the original, is unique up to reflection. -/
theorem unique_partner {p q r : ℂ[X]} (hp : Sext p) (hq : Sext q) (hr : Sext r)
    (hq' : Matches 10 p q) (hr' : Matches 10 p r)
    (nq : ¬ Mirrors p q) (nr : ¬ Mirrors p r) : Mirrors q r := by
  obtain ⟨t,l,v,_,_,e1,h1⟩ := (classification hp hq).mp ⟨hq',nq⟩
  obtain ⟨s,m,u,_,_,e2,h2⟩ := (classification hp hr).mp ⟨hr',nr⟩
  obtain ⟨ht,ha,_,_,hd⟩ := unique_F (e1.symm.trans e2)
  rw [← ht,← ha,← hd] at h2
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
    first | exact .inl rfl | right; simp only [flip,neg_neg,neg_zero]

lemma row_two {K : Type} [Field K] [CharZero K] (t a b c d : K) :
    (record (F t a b c d)).coeff 13 = 105*t^2 := by
  rw [record_F]
  simp only [rho,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [r0,r1,r2,Nat.choose]
  ring

/-- A sufficient ten-row list, not an assertion of sparse optimality. -/
theorem sparse {p q : ℂ[X]} (hp : Sext p) (hq : Sext q)
    (h : ∀ j : ℕ, j = 1 ∨ (3 ≤ j ∧ j ≤ 10) ∨ j = 12 →
      (record p).coeff (15-j) = (record q).coeff (15-j)) : Mirrors p q := by
  have h2 : (record p).coeff 13 = (record q).coeff 13 := by
    obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hp
    obtain ⟨s,A,B,E,D,rfl⟩ := exists_F hq
    have he := h 1 (by omega)
    norm_num only [Nat.reduceSub] at he
    rw [heat_first,heat_first] at he
    have ht := mul_left_cancel₀ (by norm_num : (15 : ℂ) ≠ 0) he
    rw [row_two,row_two,ht]
  have h10 : Matches 10 p q := by
    intro i hi hj
    by_cases e : i = 2
    · subst i; exact h2
    exact h i (by omega)
  have h11 := (eleventh_iff hp hq).mpr ((tenth_iff hp hq).mp h10)
  apply sharp_upper complex_cube hp hq
  intro i hi hu
  by_cases e : i = 12
  · exact h i (by omega)
  exact h11 i hi (by omega)

end Sextic
