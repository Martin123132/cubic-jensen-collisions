import Tangent
import Mathlib.Tactic.IntervalCases
noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
open Sextic

/-- Index j reads t^(15-j) of the normalized *actual* heat discriminant. -/
def row (j : ℕ) (x : Source) : ℂ := (sample x).coeff (15-j)

theorem read0 (x : Source) :
    row 0 x = r0 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth0 : ContDiff ℂ 1 (row 0) := by
  change ContDiff ℂ 1 (fun x => row 0 x)
  simp only [read0,r0]
  fun_prop

theorem read1 (x : Source) :
    row 1 x = r1 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth1 : ContDiff ℂ 1 (row 1) := by
  change ContDiff ℂ 1 (fun x => row 1 x)
  simp only [read1,r1]
  fun_prop

theorem read2 (x : Source) :
    row 2 x = r2 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth2 : ContDiff ℂ 1 (row 2) := by
  change ContDiff ℂ 1 (fun x => row 2 x)
  simp only [read2,r2]
  fun_prop

theorem read3 (x : Source) :
    row 3 x = r3 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth3 : ContDiff ℂ 1 (row 3) := by
  change ContDiff ℂ 1 (fun x => row 3 x)
  simp only [read3,r3]
  fun_prop

theorem read4 (x : Source) :
    row 4 x = r4 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth4 : ContDiff ℂ 1 (row 4) := by
  change ContDiff ℂ 1 (fun x => row 4 x)
  simp only [read4,r4]
  fun_prop

theorem read5 (x : Source) :
    row 5 x = r5 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth5 : ContDiff ℂ 1 (row 5) := by
  change ContDiff ℂ 1 (fun x => row 5 x)
  simp only [read5,r5]
  fun_prop

theorem read6 (x : Source) :
    row 6 x = r6 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth6 : ContDiff ℂ 1 (row 6) := by
  change ContDiff ℂ 1 (fun x => row 6 x)
  simp only [read6,r6]
  fun_prop

theorem read7 (x : Source) :
    row 7 x = r7 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth7 : ContDiff ℂ 1 (row 7) := by
  change ContDiff ℂ 1 (fun x => row 7 x)
  simp only [read7,r7]
  fun_prop

theorem read8 (x : Source) :
    row 8 x = r8 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth8 : ContDiff ℂ 1 (row 8) := by
  change ContDiff ℂ 1 (fun x => row 8 x)
  simp only [read8,r8]
  fun_prop

theorem read9 (x : Source) :
    row 9 x = r9 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth9 : ContDiff ℂ 1 (row 9) := by
  change ContDiff ℂ 1 (fun x => row 9 x)
  simp only [read9,r9]
  fun_prop

theorem read10 (x : Source) :
    row 10 x = r10 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth10 : ContDiff ℂ 1 (row 10) := by
  change ContDiff ℂ 1 (fun x => row 10 x)
  simp only [read10,r10]
  fun_prop

theorem read11 (x : Source) :
    row 11 x = r11 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth11 : ContDiff ℂ 1 (row 11) := by
  change ContDiff ℂ 1 (fun x => row 11 x)
  simp only [read11,r11]
  fun_prop

theorem read12 (x : Source) :
    row 12 x = r12 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth12 : ContDiff ℂ 1 (row 12) := by
  change ContDiff ℂ 1 (fun x => row 12 x)
  simp only [read12,r12]
  fun_prop

theorem read13 (x : Source) :
    row 13 x = r13 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth13 : ContDiff ℂ 1 (row 13) := by
  change ContDiff ℂ 1 (fun x => row 13 x)
  simp only [read13,r13]
  fun_prop

theorem read14 (x : Source) :
    row 14 x = r14 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth14 : ContDiff ℂ 1 (row 14) := by
  change ContDiff ℂ 1 (fun x => row 14 x)
  simp only [read14,r14]
  fun_prop

theorem read15 (x : Source) :
    row 15 x = r15 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [row,sample_eq]
  simp only [rho,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem smooth15 : ContDiff ℂ 1 (row 15) := by
  change ContDiff ℂ 1 (fun x => row 15 x)
  simp only [read15,r15]
  fun_prop

/-- Take the leading m rows, counting the constant monic entry as row zero. -/
def observe (m : ℕ) (x : Source) (i : Fin m) := row i.val x

theorem smooth_row (j : ℕ) (h : j < 16) : ContDiff ℂ 1 (row j) := by
  interval_cases j
  · exact smooth0
  · exact smooth1
  · exact smooth2
  · exact smooth3
  · exact smooth4
  · exact smooth5
  · exact smooth6
  · exact smooth7
  · exact smooth8
  · exact smooth9
  · exact smooth10
  · exact smooth11
  · exact smooth12
  · exact smooth13
  · exact smooth14
  · exact smooth15

theorem smooth_observe {m : ℕ} (h : m ≤ 16) : ContDiff ℂ 1 (observe m) := by
  apply contDiff_pi.mpr
  intro i
  exact smooth_row i.val (i.isLt.trans_le h)

theorem read_deriv {m : ℕ} (hm : m ≤ 16) (x v : Source) (i : Fin m) :
    (fderiv ℂ (observe m) x v) i = fderiv ℂ (row i.val) x v := by
  have h := ((smooth_observe hm).differentiable (by decide) x).hasFDerivAt
  let proj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i)
  have eq : row i.val = proj ∘ observe m := rfl
  rw [eq,(proj.hasFDerivAt.comp x h).fderiv]
  rfl

def Blind (m : ℕ) (x v : Source) := ∀ j, j ≤ m → fderiv ℂ (row j) x v = 0

theorem blind_iff {m : ℕ} (h : m ≤ 15) (x v : Source) :
    Blind m x v ↔ fderiv ℂ (observe (m+1)) x v = 0 := by
  constructor
  · intro hv
    funext i
    rw [read_deriv (by omega),hv i.val (by omega)]
    rfl
  intro he j hj
  rw [← read_deriv (m := m+1) (by omega) x v ⟨j,by omega⟩,he]
  rfl

end Rank
end Timing
