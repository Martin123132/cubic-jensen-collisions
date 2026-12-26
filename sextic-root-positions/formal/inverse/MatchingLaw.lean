import DiscMatch

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- R1's disc matching principle, including a zero radius. No a priori
    bound on the intermediate roots is needed beyond the disc cover. -/
theorem matching_law {n : ℕ} {P : Segment → ℂ[X]} (a b : Segment)
    (hm : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree = n)
    (hc : ∀ z, Continuous (fun t => (P t).eval z))
    {r : ℝ} (hr : 0 ≤ r)
    (near : ∀ t, ∀ w ∈ (P t).roots, ∃ x ∈ (P a).roots, dist w x ≤ r) :
    bottleneck (P a).roots (P b).roots ≤ 2*n*r := by
  obtain ⟨u,hu⟩ := Timing.enumerate (P a).roots
    (((IsAlgClosed.splits _).natDegree_eq_card_roots).symm.trans (hd a))
  have bound (t : Segment) (w : ℂ) (hw : w ∈ (P t).roots) : ‖w‖ ≤ r + ‖u‖ := by
    obtain ⟨x,hx,dx⟩ := near t w hw
    rw [← hu,entries] at hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    rw [← dist_zero_right]
    apply (dist_triangle w (u i) 0).trans
    rw [dist_zero_right]
    exact add_le_add dx (norm_le_pi_norm u i)
  have lim : Tendsto (fun x : ℝ => 2*(n:ℝ)*x) (𝓝[>] r) (𝓝 (2*n*r)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have gt : r < x := hx
  apply disc_match a b hm hd hc (add_nonneg hr (norm_nonneg _)) bound (hr.trans_lt gt)
  intro t w hw
  obtain ⟨y,hy,h⟩ := near t w hw
  exact ⟨y,hy,h.trans gt.le⟩

end Inverse
