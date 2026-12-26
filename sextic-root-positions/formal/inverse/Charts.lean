import Labels
import Lower

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

namespace Frame
variable {b d : ℂ} {f : Frame b d} (g : f.System)

def chart (k l i j : Fin 3) (q : Source) : Source :=
  ((g k).mean q,(g l).mean q,(g i).split q,(g j).split q)

theorem chart_smooth (k l i j : Fin 3) :
    ContDiffAt ℂ 1 (chart g k l i j) (Timing.base b d) :=
  (g k).smoothMean.prodMk ((g l).smoothMean.prodMk
    ((g i).smoothSplit.prodMk (g j).smoothSplit))

theorem differential (k l i j : Fin 3) (v : Source) :
    fderiv ℂ (chart g k l i j) (Timing.base b d) v = f.rows k l i j v := by
  have h := ((chart_smooth g k l i j).differentiableAt (by decide)).hasFDerivAt
  exact (h.comp_hasDerivAt_of_eq 0 (Branch.ray_deriv b d v) (Branch.ray_zero b d v).symm).unique
    (combine ((g k).mean_ray v) (combine ((g l).mean_ray v)
      (combine ((g i).split_ray v) ((g j).split_ray v))))

theorem local_lower {k l i j : Fin 3} (ev : (f.point k).M ≠ (f.point l).M)
    (od : i ≠ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ s ∈ 𝓝 (Timing.base b d),
      ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (chart g k l i j x) (chart g k l i j y) := by
  apply lower (chart_smooth g k l i j)
  intro x y eq
  rw [differential,differential] at eq
  exact f.rows_injective ev od eq

theorem common_lower {k l : Fin 3} (ev : (f.point k).M ≠ (f.point l).M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ s ∈ 𝓝 (Timing.base b d),
      ∀ i j : Fin 3, i ≠ j → ∀ x ∈ s, ∀ y ∈ s,
        dist x y ≤ K * dist (chart g k l i j x) (chart g k l i j y) := by
  have h : ∀ i j : Fin 3,
      ∃ K : ℝ, ∃ s : Set Source, 0 ≤ K ∧ s ∈ 𝓝 (Timing.base b d) ∧
        (i ≠ j → ∀ x ∈ s, ∀ y ∈ s,
          dist x y ≤ K * dist (chart g k l i j x) (chart g k l i j y)) := by
    intro i j
    by_cases ne : i ≠ j
    · obtain ⟨K,hK,s,hs,m⟩ := local_lower g ev ne
      exact ⟨K,s,hK,hs,fun _ => m⟩
    exact ⟨0,Set.univ,le_rfl,univ_mem,fun e => (ne e).elim⟩
  choose C U hu using h
  let I := (Finset.univ : Finset (Fin 3 × Fin 3))
  let K := I.sup' Finset.univ_nonempty (fun u => C u.1 u.2)
  have big (i j : Fin 3) : C i j ≤ K :=
    Finset.le_sup' (f := fun u : Fin 3 × Fin 3 => C u.1 u.2) (Finset.mem_univ (i,j))
  have hU : ∀ᶠ q in 𝓝 (Timing.base b d), ∀ i j, q ∈ U i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hu i j).2.1
  refine ⟨K,(hu 0 0).1.trans (big 0 0),{q | ∀ i j, q ∈ U i j},hU,?_⟩
  intro i j ne x hx y hy
  exact ((hu i j).2.2 ne x (hx i j) y (hy i j)).trans
    (mul_le_mul_of_nonneg_right (big i j) dist_nonneg)

end Frame
end Timing
