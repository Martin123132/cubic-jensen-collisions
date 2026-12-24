import Remainders

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]

variable (u a b c d : K)
set_option linter.unusedSimpArgs false

lemma start : p6 u a b c d = F u a b c d := by
  simp only [F, p6, f60, f61, f62, f63, f64, f65, f66,
    map_add, map_mul, map_pow, map_zero, map_one, map_ofNat]
  ring

lemma start' : p5 u a b c d = derivative (F u a b c d) := by
  simp only [F, p5, f50, f51, f52, f53, f54, f55, derivative_add,
    derivative_C_mul, derivative_X_pow, derivative_X, derivative_C]
  norm_num
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, C_ofNat]
  ring

theorem finish [IsDomain K] [CharZero K]
    (h1 : f11 u a b c d ≠ 0) (h2 : f22 u a b c d ≠ 0)
    (h3 : f33 u a b c d ≠ 0) (h4 : f44 u a b c d ≠ 0) :
    (F u a b c d).discr = -f00 u a b c d := by
  have h5 : f55 u a b c d ≠ 0 := by norm_num [f55]
  have e0 : (p1 u a b c d).resultant (p0 u a b c d) 1 0 =
      (f11 u a b c d)^(2*0) * f00 u a b c d := by simp [p0]
  have e1 : (p2 u a b c d).resultant (p1 u a b c d) 2 1 =
      (f22 u a b c d)^(2*1) * f00 u a b c d := by
    refine descend 0 _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h1 (step1 u a b c d) e0
    · unfold p1; compute_degree!
    · unfold p0; compute_degree!
    · compute_degree!
    · simp only [p1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
  have e2 : (p3 u a b c d).resultant (p2 u a b c d) 3 2 =
      (f33 u a b c d)^(2*2) * f00 u a b c d := by
    refine descend 1 _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h2 (step2 u a b c d) e1
    · unfold p2; compute_degree!
    · unfold p1; compute_degree!
    · compute_degree!
    · simp only [p2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
  have e3 : (p4 u a b c d).resultant (p3 u a b c d) 4 3 =
      (f44 u a b c d)^(2*3) * f00 u a b c d := by
    refine descend 2 _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h3 (step3 u a b c d) e2
    · unfold p3; compute_degree!
    · unfold p2; compute_degree!
    · compute_degree!
    · simp only [p3, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
  have e4 : (p5 u a b c d).resultant (p4 u a b c d) 5 4 =
      (f55 u a b c d)^(2*4) * f00 u a b c d := by
    refine descend 3 _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h4 (step4 u a b c d) e3
    · unfold p4; compute_degree!
    · unfold p3; compute_degree!
    · compute_degree!
    · simp only [p4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
  have e5 : (p6 u a b c d).resultant (p5 u a b c d) 6 5 =
      (f66 u a b c d)^(2*5) * f00 u a b c d := by
    refine descend 4 _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h5 (step5 u a b c d) e4
    · unfold p5; compute_degree!
    · unfold p4; compute_degree!
    · compute_degree!
    · simp only [p5, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
  obtain ⟨hm,hd⟩ := shape u a b c d
  have he := resultant_deriv (f := F u a b c d)
    (by rw [← natDegree_pos_iff_degree_pos,hd]; decide)
  rw [hd,hm.leadingCoeff] at he
  rw [start,start'] at e5
  norm_num [f66] at e5 he
  rw [e5] at he
  linear_combination he

end Sextic
