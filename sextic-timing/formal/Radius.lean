import Dilation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

def rootSize (j : ℕ) (z : ℂ) : ℝ := ‖z‖ ^ ((j:ℝ)⁻¹)

def radius (x : Source) : ℝ :=
  max (rootSize 3 x.1) (max (rootSize 4 x.2.1)
    (max (rootSize 5 x.2.2.1) (rootSize 6 x.2.2.2)))

def common (x y : Source) := max (radius x) (radius y)

theorem size_nonneg (j : ℕ) (z : ℂ) : 0 ≤ rootSize j z :=
  Real.rpow_nonneg (norm_nonneg z) _

theorem common_nonneg (x y : Source) : 0 ≤ common x y :=
  le_max_of_le_left (le_max_of_le_left (size_nonneg ..))

theorem size_pow {j : ℕ} (hj : j ≠ 0) (z : ℂ) : rootSize j z ^ j = ‖z‖ :=
  Real.rpow_inv_natCast_pow (norm_nonneg z) hj

theorem size_le {j : ℕ} (hj : j ≠ 0) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    rootSize j z ≤ r ↔ ‖z‖ ≤ r^j := by
  rw [← pow_le_pow_iff_left₀ (size_nonneg ..) hr hj,size_pow hj]

theorem size_lt {j : ℕ} (hj : j ≠ 0) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    rootSize j z < r ↔ ‖z‖ < r^j := by
  rw [← pow_lt_pow_iff_left₀ (size_nonneg ..) hr hj,size_pow hj]

theorem radius_le {r : ℝ} (hr : 0 ≤ r) (x : Source) :
    radius x ≤ r ↔ ‖x.1‖ ≤ r^3 ∧ ‖x.2.1‖ ≤ r^4 ∧ ‖x.2.2.1‖ ≤ r^5 ∧ ‖x.2.2.2‖ ≤ r^6 := by
  simp only [radius,max_le_iff,size_le (by decide : 3 ≠ 0) hr,
    size_le (by decide : 4 ≠ 0) hr,size_le (by decide : 5 ≠ 0) hr,
    size_le (by decide : 6 ≠ 0) hr]

theorem common_zero (x y : Source) : common x y = 0 ↔ x = 0 ∧ y = 0 := by
  have h : common x y = 0 ↔ common x y ≤ 0 :=
    ⟨fun e => e.le,fun le => le_antisymm le (common_nonneg x y)⟩
  rw [h,common,max_le_iff,
    radius_le le_rfl,radius_le le_rfl]
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨A,B,E,D⟩
  simp [Prod.ext_iff]

theorem dilated_size {r : ℝ} (hr : 0 < r) (j : ℕ) (z : ℂ) :
    ‖(((r:ℂ)⁻¹)^j * z)‖ = (r^j)⁻¹ * ‖z‖ := by
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,inv_pow]

theorem normal_le {r : ℝ} (hr : 0 < r) (x : Source) :
    ‖dilate r⁻¹ x‖ ≤ 1 ↔ radius x ≤ r := by
  simp only [dilate,Prod.norm_def,max_le_iff,Complex.ofReal_inv,dilated_size hr,
    inv_mul_le_one₀ (pow_pos hr _),radius_le hr.le]

theorem normal_lt {r : ℝ} (hr : 0 < r) (x : Source) :
    ‖dilate r⁻¹ x‖ < 1 ↔ radius x < r := by
  simp only [dilate,Prod.norm_def,max_lt_iff,Complex.ofReal_inv,dilated_size hr,
    inv_mul_lt_iff₀ (pow_pos hr _),mul_one,radius,size_lt (by decide : 3 ≠ 0) hr.le,
    size_lt (by decide : 4 ≠ 0) hr.le,size_lt (by decide : 5 ≠ 0) hr.le,
    size_lt (by decide : 6 ≠ 0) hr.le]

/-- Exact common normalization, even if just one member is zero. -/
theorem normalize {x y : Source} (hr : 0 < common x y) :
    max ‖dilate (common x y)⁻¹ x‖ ‖dilate (common x y)⁻¹ y‖ = 1 := by
  apply le_antisymm
  · rw [max_le_iff,normal_le hr,normal_le hr,← max_le_iff]
    exact le_rfl
  · apply le_of_not_gt
    rw [max_lt_iff,normal_lt hr,normal_lt hr,← max_lt_iff]
    exact lt_irrefl _

end Global
end Timing
