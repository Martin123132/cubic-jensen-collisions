import CompactPairs
import Radius
import TimeScale

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem dilate_act (r : ℝ) (s : Bool) (y : Source) :
    act s (dilate r y) = dilate r (act s y) := by
  cases s <;> simp [act,dilate,mirror]

theorem choose_sign (x y : Source) : ∃ s, dist x (act s y) = quotientDist x y := by
  rcases le_total (dist x y) (dist x (mirror y)) with h|h
  · exact ⟨false,(min_eq_left h).symm⟩
  · exact ⟨true,(min_eq_right h).symm⟩

theorem undo {r K t : ℝ} (hr : 0 < r) (i : ℕ) (a b : ℂ)
    (h : dist ((↑(r⁻¹):ℂ)^(i+2)*a) ((↑(r⁻¹):ℂ)^(i+2)*b) ≤ K * ((r⁻¹)^2*t)) :
    dist a b ≤ K * r^i * t := by
  rw [scale_dist (inv_pos.mpr hr).le,inv_pow,inv_mul_le_iff₀ (pow_pos hr _)] at h
  refine h.trans_eq ?_
  rw [pow_add,inv_pow]
  field_simp

/-- Equation (10), retaining the common sign inside the quantifier over pairs.
No bound on the unscaled inputs. -/
theorem weighted :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Source, ∃ s : Bool,
      dist x.1 (act s y).1 ≤ K * common x y ^ 1 * timing x y ∧
      dist x.2.1 (act s y).2.1 ≤ K * common x y ^ 2 * timing x y ∧
      dist x.2.2.1 (act s y).2.2.1 ≤ K * common x y ^ 3 * timing x y ∧
      dist x.2.2.2 (act s y).2.2.2 ≤ K * common x y ^ 4 * timing x y := by
  obtain ⟨K,hK,b⟩ := normalized
  refine ⟨K,hK,?_⟩
  intro x y
  rcases (common_nonneg x y).eq_or_lt with hz|hr
  · obtain ⟨rfl,rfl⟩ := (common_zero x y).mp hz.symm
    refine ⟨false,?_⟩
    simp [act,hz.symm]
  have h := b _ _ (normalize hr)
  obtain ⟨s,e⟩ := choose_sign (dilate (common x y)⁻¹ x) (dilate (common x y)⁻¹ y)
  rw [← e,dilate_act,timing_scaling (inv_pos.mpr hr)] at h
  simp only [dilate,Prod.dist_eq,max_le_iff] at h
  exact ⟨s,undo hr 1 _ _ h.1,undo hr 2 _ _ h.2.1,undo hr 3 _ _ h.2.2.1,
    undo hr 4 _ _ h.2.2.2⟩

theorem radius_bound {B : ℝ} {x : Source} (hx : ‖x‖ ≤ B) : radius x ≤ max 1 B := by
  have hm : 1 ≤ max 1 B := le_max_left ..
  rw [radius_le (zero_le_one.trans hm)]
  simp only [Prod.norm_def,max_le_iff] at hx
  have le (j : ℕ) (hj : j ≠ 0) : B ≤ max 1 B ^ j :=
    (le_max_right ..).trans (le_self_pow₀ hm hj)
  exact ⟨hx.1.trans (le 3 (by decide)),hx.2.1.trans (le 4 (by decide)),
    hx.2.2.1.trans (le 5 (by decide)),hx.2.2.2.trans (le 6 (by decide))⟩

/-- A single constant works for two varying sources, including the origin. -/
theorem bounded_slice (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Source, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ∃ s, dist x (act s y) ≤ K * timing x y := by
  obtain ⟨K,hK,w⟩ := weighted
  have hm : 1 ≤ max 1 B := le_max_left ..
  refine ⟨K * max 1 B ^ 4,mul_nonneg hK (by positivity),?_⟩
  intro x y hx hy
  obtain ⟨s,h⟩ := w x y
  have hr : common x y ≤ max 1 B := max_le (radius_bound hx) (radius_bound hy)
  have le (i : ℕ) (hi : i ≤ 4) :
      K * common x y ^ i * timing x y ≤ K * max 1 B ^ 4 * timing x y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (common_nonneg ..) hr i).trans (pow_le_pow_right₀ hm hi)) hK)
      (optimal_time ..).1
  refine ⟨s,?_⟩
  simp only [Prod.dist_eq,max_le_iff]
  exact ⟨h.1.trans (le 1 (by decide)),h.2.1.trans (le 2 (by decide)),
    h.2.2.1.trans (le 3 (by decide)),h.2.2.2.trans (le 4 le_rfl)⟩

end Global
end Timing
