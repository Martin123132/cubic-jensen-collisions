import FiveFactors
import SliceCosts

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Sextic Positions Timing Slice
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {p q : ℂ[X]}

theorem count (hp : Sext p) : p.roots.card = 6 :=
  ((IsAlgClosed.splits p).natDegree_eq_card_roots).symm.trans hp.2.1

theorem cash (hp : Sext p) (hq : Sext q) :
    0 ≤ bottleneck p.roots q.roots := (optimal ((count hp).trans (count hq).symm)).1

/-- Taking the fifth power after matching, with no division by a distance.
    In particular this handles equal coefficients. -/
theorem oriented (hp : Sext p) (hq : Sext q) (bp : Inside p 1) (bq : Inside q 1)
    (e : Touch p 1) :
    bottleneck p.roots q.roots ^ 5 ≤ 12^5 * (2*L*dist (vec p) (vec q)) := by
  let a := 2*L*dist (vec p) (vec q)
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) L_pos.le) dist_nonneg
  by_contra! too
  obtain ⟨w,lo,hi⟩ := exists_between (show a < (bottleneck p.roots q.roots / 12)^5 by
    rw [div_pow,lt_div_iff₀ (by norm_num : (0:ℝ) < 12^5),mul_comm]; exact too)
  let r := w ^ ((5:ℝ)⁻¹)
  have pos := ha.trans_lt lo
  have hr : 0 < r := Real.rpow_pos_of_pos pos _
  have er : r^5 = w := by
    simpa [r] using Real.rpow_inv_natCast_pow pos.le (by decide : (5:ℕ) ≠ 0)
  have near (t : Segment) (z : ℂ) (hz : z ∈ (join p q t).roots) :
      ∃ x ∈ (join p q 0).roots, dist z x ≤ r := by
    rw [first]
    apply close_root hp e _ hr
    rw [er]
    apply lt_of_le_of_lt _ lo
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (join_price hp hq bp bq t hz) (by norm_num)
  have b := disc_match (P := join p q) (n := 6) 0 1
    (fun t => (join_sext hp hq t).1) (fun t => (join_sext hp hq t).2.1)
    (join_cont p q) (by norm_num : (0:ℝ) ≤ 21) (join_bound hp hq bp bq) hr near
  rw [first,last] at b
  norm_num at b
  apply hi.not_ge
  rw [← er]
  exact pow_le_pow_left₀ (div_nonneg (cash hp hq) (by norm_num))
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 12)).mpr (by linarith)) 5

theorem reflected (hq : Sext q) : q.comp (-X) = q.scaleRoots (-1) := by
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hq
  rw [Sextic.flip,chart_scale (by norm_num : (-1:ℂ) ≠ 0)]
  norm_num

theorem flip_roots (hq : Sext q) :
    (q.comp (-X)).roots = q.roots.map Neg.neg := by
  rw [reflected hq,roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (by norm_num))]
  simp only [neg_one_mul]

theorem flip_inside (hq : Sext q) (b : Inside q 1) : Inside (q.comp (-X)) 1 := by
  intro x hx
  rw [flip_roots hq] at hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  rw [norm_neg]; exact b z hz

theorem space_nonneg (hp : Sext p) (hq : Sext q) : 0 ≤ space p q := by
  exact le_min (cash hp hq) (optimal (by rw [Multiset.card_map,count hp,count hq])).1

def priceBound := (12:ℝ)^5*(2*L)

theorem priceBound_pos : 0 < priceBound := by
  have := L_pos
  unfold priceBound
  positivity

theorem oriented_min (hp : Sext p) (hq : Sext q) (bp : Inside p 1) (bq : Inside q 1)
    (e : Touch p 1) :
    space p q ^ 5 ≤ priceBound *
      min (dist (vec p) (vec q)) (dist (vec p) (vec (q.comp (-X)))) := by
  rw [mul_min_of_nonneg _ _ priceBound_pos.le]
  apply le_min
  · apply (pow_le_pow_left₀ (space_nonneg hp hq) (min_le_left ..) 5).trans
    rw [priceBound,mul_assoc]
    exact oriented hp hq bp bq e
  have h : Sext (q.comp (-X)) := by rw [reflected hq]; exact scale_sext hq _
  have le : space p q ≤ bottleneck p.roots (q.comp (-X)).roots := by
    rw [flip_roots hq]; exact min_le_right ..
  apply (pow_le_pow_left₀ (space_nonneg hp hq) le 5).trans
  rw [priceBound,mul_assoc]
  exact oriented hp h bp (flip_inside hq bq) e

end Inverse
