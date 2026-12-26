import Sources

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem product_coeff (s : Finset (Fin n)) (j : ℕ) :
    ContDiff ℂ 1 (fun u : Tuple n => (∏ i ∈ s, (X-C (u i))).coeff j) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,coeff_mul,coeff_sub,coeff_C]
    apply ContDiff.sum
    intro k _
    apply ContDiff.mul _ (ih _)
    apply ContDiff.sub contDiff_const
    split_ifs
    · fun_prop
    · exact contDiff_const

theorem smooth_src (j : ℕ) :
    ContDiff ℂ 1 (fun u : Tuple n => (src u).coeff j) := product_coeff _ _

theorem smooth_act {A : ℕ → Plane → ℂ} (h : ∀ i, ContDiff ℂ 1 (A i)) :
    ContDiff ℂ 1 (fun v : Tuple n × Plane =>
      act A (n := n) (fun i => (src v.1).coeff i.val) v.2) := by
  unfold act
  apply ContDiff.sum
  intro i _
  exact ((smooth_src i.val).comp contDiff_fst).mul ((h _).comp contDiff_snd)

theorem smooth_val :
    ContDiff ℂ 1 (fun v : Tuple n × Plane => val v.1 v.2) := by
  simp_rw [val_expansion]
  exact smooth_act smoothJ

theorem smooth_slope :
    ContDiff ℂ 1 (fun v : Tuple n × Plane => slope v.1 v.2) := by
  simp_rw [slope_expansion]
  exact smooth_act smoothK

theorem smooth_heat (t : ℂ) (j : ℕ) :
    ContDiff ℂ 1 (fun u : Tuple n => (heat t (src u)).coeff j) := by
  simp only [heat,src_degree,series,finsetSum_coeff,coeff_C_mul,coeff_iterate_derivative,nsmul_eq_mul]
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (contDiff_const.mul (smooth_src _))

theorem smooth_first (t : ℂ) (j : ℕ) :
    ContDiff ℂ 1 (fun u : Tuple n => (heat t (src u)).derivative.coeff j) := by
  simp only [coeff_derivative]
  exact (smooth_heat t _).mul contDiff_const

end Forward
