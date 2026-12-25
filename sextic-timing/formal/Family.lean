import Three

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Sextic

abbrev Source := ℂ × ℂ × ℂ × ℂ

def sample (q : Source) := record (F 0 q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem sample_eq (q : Source) : sample q = rho q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [sample,record_F,map_zero,add_zero,comp_X]

theorem sample_shape (q : Source) : (sample q).Monic ∧ (sample q).natDegree = 15 := by
  rw [sample_eq]
  have hu : (rho q.1 q.2.1 q.2.2.1 q.2.2.2).natDegree ≤ 15 := by
    unfold rho
    compute_degree!
  have he : (rho q.1 q.2.1 q.2.2.1 q.2.2.2).coeff 15 = 1 := by
    simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow,r0]
    norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 15 hu he,
    natDegree_eq_of_le_of_coeff_ne_zero hu (by rw [he]; exact one_ne_zero)⟩

@[fun_prop] theorem row0 : Continuous (fun q : Source => r0 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r0
  fun_prop

@[fun_prop] theorem row1 : Continuous (fun q : Source => r1 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r1
  fun_prop

@[fun_prop] theorem row2 : Continuous (fun q : Source => r2 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r2
  fun_prop

@[fun_prop] theorem row3 : Continuous (fun q : Source => r3 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r3
  fun_prop

@[fun_prop] theorem row4 : Continuous (fun q : Source => r4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r4
  fun_prop

@[fun_prop] theorem row5 : Continuous (fun q : Source => r5 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r5
  fun_prop

@[fun_prop] theorem row6 : Continuous (fun q : Source => r6 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r6
  fun_prop

@[fun_prop] theorem row7 : Continuous (fun q : Source => r7 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r7
  fun_prop

@[fun_prop] theorem row8 : Continuous (fun q : Source => r8 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r8
  fun_prop

@[fun_prop] theorem row9 : Continuous (fun q : Source => r9 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r9
  fun_prop

@[fun_prop] theorem row10 : Continuous (fun q : Source => r10 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r10
  fun_prop

@[fun_prop] theorem row11 : Continuous (fun q : Source => r11 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r11
  fun_prop

@[fun_prop] theorem row12 : Continuous (fun q : Source => r12 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r12
  fun_prop

@[fun_prop] theorem row13 : Continuous (fun q : Source => r13 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r13
  fun_prop

@[fun_prop] theorem row14 : Continuous (fun q : Source => r14 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r14
  fun_prop

@[fun_prop] theorem row15 : Continuous (fun q : Source => r15 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold r15
  fun_prop

theorem sample_cont (i : ℕ) : Continuous (fun q => (sample q).coeff i) := by
  simp only [sample_eq,rho,coeff_add,coeff_C_mul]
  fun_prop

end Timing
