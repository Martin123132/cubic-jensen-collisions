import Observations

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
open S4

theorem slope7 (x v : Source) :
    fderiv ℂ (row 7) x v = J7 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G7 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G7; fun_prop
  have he : row 7 = g ∘ invariant := by
    funext q
    rw [read7]
    exact (g7_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J7; fun_prop
  · intro z
    exact sec7 _ _ _ _ _ _ _ _ _ _ _

theorem slope8 (x v : Source) :
    fderiv ℂ (row 8) x v = J8 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G8 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G8; fun_prop
  have he : row 8 = g ∘ invariant := by
    funext q
    rw [read8]
    exact (g8_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J8; fun_prop
  · intro z
    exact sec8 _ _ _ _ _ _ _ _ _ _ _

theorem slope9 (x v : Source) :
    fderiv ℂ (row 9) x v = J9 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G9 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G9; fun_prop
  have he : row 9 = g ∘ invariant := by
    funext q
    rw [read9]
    exact (g9_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J9; fun_prop
  · intro z
    exact sec9 _ _ _ _ _ _ _ _ _ _ _

theorem slope10 (x v : Source) :
    fderiv ℂ (row 10) x v = J10 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G10; fun_prop
  have he : row 10 = g ∘ invariant := by
    funext q
    rw [read10]
    exact (g10_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J10; fun_prop
  · intro z
    exact sec10 _ _ _ _ _ _ _ _ _ _ _

end Rank
end Timing
