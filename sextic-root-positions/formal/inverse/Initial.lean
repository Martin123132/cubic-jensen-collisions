import Observations

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
open S4

theorem slope3 (x v : Source) :
    fderiv ℂ (row 3) x v = J3 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G3; fun_prop
  have he : row 3 = g ∘ invariant := by
    funext q
    rw [read3]
    exact (g3_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J3; fun_prop
  · intro z
    exact sec3 _ _ _ _ _ _ _ _ _ _ _

theorem slope4 (x v : Source) :
    fderiv ℂ (row 4) x v = J4 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G4 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G4; fun_prop
  have he : row 4 = g ∘ invariant := by
    funext q
    rw [read4]
    exact (g4_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J4; fun_prop
  · intro z
    exact sec4 _ _ _ _ _ _ _ _ _ _ _

theorem slope5 (x v : Source) :
    fderiv ℂ (row 5) x v = J5 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G5 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G5; fun_prop
  have he : row 5 = g ∘ invariant := by
    funext q
    rw [read5]
    exact (g5_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J5; fun_prop
  · intro z
    exact sec5 _ _ _ _ _ _ _ _ _ _ _

theorem slope6 (x v : Source) :
    fderiv ℂ (row 6) x v = J6 (invariant x).1 (invariant x).2.1 (invariant x).2.2.1
      (invariant x).2.2.2.1 (invariant x).2.2.2.2 (tangent x v).1 (tangent x v).2.1
      (tangent x v).2.2.1 (tangent x v).2.2.2.1 (tangent x v).2.2.2.2 0 := by
  let g : Five → ℂ := fun q => G6 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hg : DifferentiableAt ℂ g (invariant x) := by unfold g G6; fun_prop
  have he : row 6 = g ∘ invariant := by
    funext q
    rw [read6]
    exact (g6_eq _ _ _ _).symm
  rw [transfer x v hg he]
  apply secant _ hg
  · unfold J6; fun_prop
  · intro z
    exact sec6 _ _ _ _ _ _ _ _ _ _ _

end Rank
end Timing
