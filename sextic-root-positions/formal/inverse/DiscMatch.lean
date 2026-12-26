import FreeCircle
import Tally

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem clear_tag {n : ℕ} {u : Fin n → ℂ} {a : Fin n → ℝ} {w : ℂ}
    (hn : ∀ i, dist (u i) w ≠ a i) :
    ∀ᶠ z in 𝓝 w, (fun i => dist (u i) z < a i) = (fun i => dist (u i) w < a i) := by
  suffices ∀ᶠ z in 𝓝 w, ∀ i, dist (u i) z < a i ↔ dist (u i) w < a i by
    exact this.mono fun _ h => funext fun i => propext (h i)
  apply eventually_all.mpr
  intro i
  have c : Continuous (fun z => dist (u i) z) := continuous_const.dist continuous_id
  rcases (hn i).lt_or_gt with h|h
  · filter_upwards [(c.tendsto w).eventually (gt_mem_nhds h)] with z hz
    exact iff_of_true hz h
  filter_upwards [(c.tendsto w).eventually (lt_mem_nhds h)] with z hz
  exact iff_of_false (not_lt_of_ge (le_of_lt hz)) (not_lt_of_ge h.le)

/-- No continuous choice of individual roots and no simple-root assumption. -/
theorem disc_match {n : ℕ} {P : Segment → ℂ[X]} (a b : Segment)
    (hm : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree = n)
    (hc : ∀ z, Continuous (fun t => (P t).eval z))
    {B r : ℝ} (hb : 0 ≤ B) (bound : ∀ t, ∀ w ∈ (P t).roots, ‖w‖ ≤ B)
    (hr : 0 < r)
    (near : ∀ t, ∀ w ∈ (P t).roots, ∃ x ∈ (P a).roots, dist w x ≤ r) :
    bottleneck (P a).roots (P b).roots ≤ 2*n*r := by
  obtain ⟨u,hu⟩ := Timing.enumerate (P a).roots
    (((IsAlgClosed.splits _).natDegree_eq_card_roots).symm.trans (hd a))
  choose R hR using fun i => free_circle u i hr
  let tag : ℂ → Fin n → Prop := fun z i => dist (u i) z < R i
  have stay : ∀ t, ∀ w ∈ (P t).roots, ∀ᶠ z in 𝓝 w, tag z = tag w := by
    intro t w hw
    obtain ⟨x,hx,h⟩ := near t w hw
    rw [← hu,entries] at hx
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
    apply clear_tag
    intro i he
    have s := (hR i).2.2 j
    rw [← he] at s
    have tri := dist_triangle (u i) (u j) w
    rw [dist_comm (u j) w] at tri
    exact s.not_ge (abs_le.mpr ⟨by linarith,by linarith [dist_triangle (u i) w (u j)]⟩)
  have same := conserve tag hm hd hc hb bound stay a b
  apply Positions.below (by positivity)
  apply match_tags same
  intro x hx y hy
  rw [← hu,entries] at hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  have m : tag (u i) i := by
    change dist (u i) (u i) < _
    rw [dist_self]; exact hr.trans (hR i).1
  rw [hy] at m
  exact le_trans (le_of_lt (show dist (u i) y < R i from m)) (hR i).2.1

end Inverse
