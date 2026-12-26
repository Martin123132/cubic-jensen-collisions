import Tally
import Mathlib.RingTheory.Polynomial.ScaleRoots

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {S T : Multiset ℂ}

/-- Transport one arbitrary multiset coupling, not just a labelled one. -/
theorem transport {d : ℝ} (m : Matched d S T) (r : ℂ) :
    Matched (‖r‖*d) (S.map (r * ·)) (T.map (r * ·)) := by
  obtain ⟨w,rfl,rfl,hw⟩ := m
  refine ⟨w.map (fun z => (r*z.1,r*z.2)),?_,?_,?_⟩
  · rw [Multiset.map_map,Multiset.map_map]; rfl
  · rw [Multiset.map_map,Multiset.map_map]; rfl
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
  change dist (r*a.1) (r*a.2) ≤ _
  rw [dist_eq_norm_sub,← mul_sub,norm_mul,← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_left (hw _ ha) (norm_nonneg _)

theorem contract (h : S.card = T.card) (r : ℂ) :
    bottleneck (S.map (r * ·)) (T.map (r * ·)) ≤ ‖r‖*bottleneck S T :=
  below (mul_nonneg (norm_nonneg _) (optimal h).1) (transport (optimal h).2 r)

theorem cost_scale (h : S.card = T.card) {r : ℂ} (hr : r ≠ 0) :
    bottleneck (S.map (r * ·)) (T.map (r * ·)) = ‖r‖*bottleneck S T := by
  apply le_antisymm (contract h r)
  have hh : (S.map (r * ·)).card = (T.map (r * ·)).card := by simpa using h
  have back := contract hh r⁻¹
  simp only [Multiset.map_map, Function.comp_def,inv_mul_cancel_left₀ hr,
    norm_inv] at back
  change bottleneck (S.map id) (T.map id) ≤ _ at back
  rw [Multiset.map_id,Multiset.map_id] at back
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hr)).mp back

def space (p q : ℂ[X]) : ℝ := min (bottleneck p.roots q.roots)
    (bottleneck p.roots (q.roots.map Neg.neg))

theorem space_scale {p q : ℂ[X]} (h : p.natDegree = q.natDegree) {r : ℂ} (hr : r ≠ 0) :
    space (p.scaleRoots r) (q.scaleRoots r) = ‖r‖ * space p q := by
  have hc : p.roots.card = q.roots.card := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,h]
  have rev : (q.roots.map (r * ·)).map Neg.neg = (q.roots.map Neg.neg).map (r * ·) := by
    simp only [Multiset.map_map, Function.comp_def, mul_neg]
  have hu := isUnit_iff_ne_zero.mpr hr
  rw [space,space,roots_scaleRoots _ hu,roots_scaleRoots _ hu,rev,
    cost_scale hc hr,cost_scale (by rw [Multiset.card_map,hc]) hr,
    mul_min_of_nonneg _ _ (norm_nonneg _)]

end Slice
