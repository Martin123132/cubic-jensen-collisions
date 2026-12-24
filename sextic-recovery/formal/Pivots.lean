import Rows

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharZero K]
variable (t a b c d : K)

lemma pivot1 :
    f11 (X+C t) (C a) (C b) (C c) (C d) ≠ 0 := by
  have hd : (f11 (X+C t) (C a) (C b) (C c) (C d)).natDegree = 10 := by
    unfold f11
    compute_degree!
  intro h
  rw [h, natDegree_zero] at hd
  contradiction

lemma pivot2 :
    f22 (X+C t) (C a) (C b) (C c) (C d) ≠ 0 := by
  have hd : (f22 (X+C t) (C a) (C b) (C c) (C d)).natDegree = 6 := by
    unfold f22
    compute_degree!
  intro h
  rw [h, natDegree_zero] at hd
  contradiction

lemma pivot3 :
    f33 (X+C t) (C a) (C b) (C c) (C d) ≠ 0 := by
  have hd : (f33 (X+C t) (C a) (C b) (C c) (C d)).natDegree = 3 := by
    unfold f33
    compute_degree!
  intro h
  rw [h, natDegree_zero] at hd
  contradiction

lemma pivot4 :
    f44 (X+C t) (C a) (C b) (C c) (C d) ≠ 0 := by
  have hd : (f44 (X+C t) (C a) (C b) (C c) (C d)).natDegree = 1 := by
    unfold f44
    compute_degree!
  intro h
  rw [h, natDegree_zero] at hd
  contradiction

end Sextic
