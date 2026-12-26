import Columns

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Row (n : ℕ) := Fin (n+1) → ℂ

variable {n : ℕ}

def act (A : ℕ → Plane → ℂ) (f : Row n) (u : Plane) :=
  ∑ i, f i * A i.val u

theorem act_smooth {A : ℕ → Plane → ℂ} (h : ∀ i, ContDiff ℂ 1 (A i)) (f : Row n) :
    ContDiff ℂ 1 (act A f) := by
  unfold act
  exact ContDiff.sum (fun i _ => contDiff_const.mul (h i.val))

theorem act_cont {A : ℕ → Plane → ℂ} (h : ∀ i, ContDiff ℂ 1 (A i)) :
    Continuous (fun v : Row n × Plane => act A v.1 v.2) := by
  unfold act
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((h i.val).continuous.comp continuous_snd)

theorem act_jet (f : Row n) (u : Plane) :
    HasDerivAt (fun z => act J f (u.1,z)) (act K f u) u.2 := by
  unfold act
  exact HasDerivAt.fun_sum (fun i _ => (jet i.val u.1 u.2).const_mul (f i))

def weight (a c : ℂ) (f : Row n) : Row n := fun i => a * f i * c^i.val

theorem act_weight (a c : ℂ) (f : Row n) (u : Plane) :
    act J (weight a c f) u = a * act J f (zoom c u) := by
  simp only [act,weight,Finset.mul_sum,scaleJ]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem jet_weight (a c : ℂ) (f : Row n) (u : Plane) :
    act K (weight a c f) u = a * c * act K f (zoom c u) := by
  simp only [act,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show a * c * (f i * K i.val (zoom c u)) = a * f i * (c * K i.val (zoom c u)) by ring,
    scaleK]
  ring

def Hits (f : Row n) (B : ℝ) : Prop :=
  ∃ u : Plane, ‖u.1‖ ≤ B ∧ act J f u = 0 ∧ act K f u = 0

theorem unscale {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {f : Row n} {B : ℝ}
    (h : Hits (weight a c f) B) : Hits f (‖c‖^2*B) := by
  obtain ⟨u,hu,hj,hk⟩ := h
  rw [act_weight] at hj
  rw [jet_weight] at hk
  refine ⟨zoom c u,?_,(mul_eq_zero.mp hj).resolve_left ha,
    (mul_eq_zero.mp hk).resolve_left (mul_ne_zero ha hc)⟩
  simp only [zoom,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

end Nearby
