import Labels
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

abbrev Times := Fin 15 → ℂ

/-- Arbitrary lists retaining all occurrences of a repeated root. -/
theorem common_lists (x y : Source) :
    ∃ u v : Times, entries u = (sample x).roots ∧ entries v = (sample y).roots ∧
      dist u v ≤ timing x y := by
  obtain ⟨m,hx,hy,hcost⟩ := (optimal_time x y).2
  have hu : ∃ w : Fin 15 → Pair, Finset.univ.val.map w = m := by
    have hc : m.toList.length = 15 := by
      rw [Multiset.length_toList,← Multiset.card_map Prod.fst m,hx,cardinal]
    rw [← hc]
    exact ⟨m.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩
  obtain ⟨w,rfl⟩ := hu
  rw [Multiset.map_map] at hx hy
  refine ⟨Prod.fst ∘ w,Prod.snd ∘ w,hx,hy,?_⟩
  exact (dist_pi_le_iff (optimal_time x y).1).mpr fun i =>
    hcost _ (Multiset.mem_map_of_mem w (Finset.mem_univ i))

def fromList (u : Times) : ℂ[X] := ∏ i, (X - C (u i))

theorem rebuild {u : Times} {x : Source} (e : entries u = (sample x).roots) :
    fromList u = sample x := by
  conv_rhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (sample_shape x).1,
    ← e,entries,Multiset.map_map]
  rfl

theorem smooth_product (s : Finset (Fin 15)) (j : ℕ) :
    ContDiff ℂ 1 (fun u : Times => (∏ i ∈ s, (X-C (u i))).coeff j) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi,mul_comm (X-C _),mul_sub,coeff_sub,coeff_mul_C]
    apply ContDiff.sub
    · cases j with
      | zero => simp only [coeff_mul_X_zero]; exact contDiff_const
      | succ j => simp only [coeff_mul_X]; exact ih j
    · exact (ih j).mul (by fun_prop)

def fromRoots (m : ℕ) (u : Times) (i : Fin m) := (fromList u).coeff (15-i.val)

theorem smooth_roots (m : ℕ) : ContDiff ℂ 1 (fromRoots m) :=
  contDiff_pi.mpr (fun i => smooth_product Finset.univ (15-i.val))

theorem list_lipschitz (m : ℕ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : Times, ‖u‖ ≤ R → ‖v‖ ≤ R →
      dist (fromRoots m u) (fromRoots m v) ≤ K * dist u v := by
  obtain ⟨K,hK⟩ := ((smooth_roots m).restrict_scalars ℝ).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_closedBall (0 : Times) R) (isCompact_closedBall _ _)
  refine ⟨K,K.coe_nonneg,fun u v hu hv => ?_⟩
  exact hK.dist_le_mul _ (by simpa [Metric.mem_closedBall] using hu)
    _ (by simpa [Metric.mem_closedBall] using hv)

theorem common_radius (B : ℝ) :
    ∃ R : ℝ, ∀ x : Source, ‖x‖ ≤ B → ∀ u : Times,
      entries u = (sample x).roots → ‖u‖ ≤ R := by
  have hc := continuous_bound sample (fun q => (sample_shape q).1)
    (fun q => (sample_shape q).2) sample_cont
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : Source) B).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨R,fun x hx u hu => ?_⟩
  apply (tuple_bound (sample_shape x).1 hu).trans
  exact le_trans (Real.le_norm_self _) (hR x (by simpa [Metric.mem_closedBall] using hx))

end Rank
end Timing
