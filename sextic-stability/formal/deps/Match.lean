import Prefix
import Classification

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharZero K]

set_option linter.unusedSimpArgs false
variable (t a b c d A B E D : K)

omit [CharZero K] in
theorem rho_flip : rho (-a) b (-c) d = rho a b c d := by
  simp only [rho,r0,r1,r2,flip3,flip4,flip5,flip6,flip7,flip8,flip9,flip10,flip11,flip12,flip13,flip14,flip15]

theorem record_reflect {p : K[X]} (hp : Sext p) :
    record (p.comp (-X)) = record p := by
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hp
  rw [flip,record_F,record_F,rho_flip]

theorem mirror_matches {p q : K[X]} (hp : Sext p) (hm : Mirrors p q) (k : ℕ) :
    Matches k p q := by
  rcases hm with rfl | rfl
  · exact fun _ _ _ => rfl
  unfold Matches
  rw [record_reflect hp]
  exact fun _ _ _ => rfl

lemma through_nine
    (h3 : r3 a b c d = r3 A B E D)
    (h4 : r4 a b c d = r4 A B E D)
    (h5 : r5 a b c d = r5 A B E D)
    (h6 : r6 a b c d = r6 A B E D)
    (h7 : r7 a b c d = r7 A B E D)
    (h8 : r8 a b c d = r8 A B E D)
    (h9 : r9 a b c d = r9 A B E D) :
    Matches 9 (F t a b c d) (F t A B E D) := by
  apply (move_iff _ _ _ _ _ _ _ _ _ (k := 9) (by decide)).mpr
  intro j hj hk
  interval_cases j <;> simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] <;>
    norm_num [r1,r2] <;> assumption

lemma ten_of_match (h : Matches 10 (F t a b c d) (F t A B E D)) :
    Ten a b c d A B E D := by
  have hm := (move_iff _ _ _ _ _ _ _ _ _ (k := 10) (by decide)).mp h
  constructor
  · have z := hm 3 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 4 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 5 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 6 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 7 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 8 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 9 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z
  · have z := hm 10 (by decide) (by decide)
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow] at z
    norm_num at z
    exact z

theorem classify {p q : K[X]} (roots : ∀ a : K, ∃ l, l^3 = a)
    (hp : Sext p) (hq : Sext q) (h : Matches 10 p q) :
    Mirrors p q ∨ Exceptional p q := by
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hp
  obtain ⟨s,A,B,E,D,rfl⟩ := exists_F hq
  have ht := same_heat _ _ _ _ _ (k := 10) (by decide) h
  subst s
  exact algebraic_classification roots t (ten_of_match _ _ _ _ _ _ _ _ _ h)

end Sextic
