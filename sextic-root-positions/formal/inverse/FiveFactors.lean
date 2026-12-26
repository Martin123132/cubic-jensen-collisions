import CoefficientBall

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing Sextic Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def Touch (p : ℂ[X]) (r : ℝ) := ∃ z ∈ p.roots, ‖z‖ = r

variable {p q : ℂ[X]} {u : Fin 6 → ℂ}

theorem zero_sum (hp : Sext p) (hu : entries u = p.roots) :
    ∑ i, u i = 0 := by
  have h := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp.1
  have hz : p.nextCoeff = 0 := by
    rw [nextCoeff,hp.2.1]; exact hp.2.2
  rw [hz,← hu] at h
  exact neg_eq_zero.mp h.symm

theorem far_factor (hp : Sext p) (hu : entries u = p.roots) (e : Touch p 1) (w : ℂ) :
    ∃ i, 1/2 ≤ ‖w-u i‖ := by
  obtain ⟨x,hx,nx⟩ := e
  rw [← hu,entries] at hx
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
  by_contra! small
  have he : ∑ i, (w - u i) = 6*w := by
    rw [Finset.sum_sub_distrib, zero_sum hp hu,sub_zero,Finset.sum_const]
    simp
  have b : ‖∑ i, (w - u i)‖ ≤ ∑ _i : Fin 6, (1/2:ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (small i).le))
  rw [he,norm_mul] at b
  norm_num at b
  have tri := norm_sub_le w (w-u j)
  rw [sub_sub_cancel,nx] at tri
  linarith [small j]

theorem close_root (hp : Sext p) (e : Touch p 1) (w : ℂ) {r : ℝ} (hr : 0 < r)
    (small : 2 * ‖p.eval w‖ < r^5) :
    ∃ x ∈ p.roots, dist w x ≤ r := by
  obtain ⟨u,hu⟩ := Timing.enumerate p.roots
    (((IsAlgClosed.splits p).natDegree_eq_card_roots).symm.trans hp.2.1)
  obtain ⟨j,hj⟩ := far_factor hp hu e w
  by_contra! no
  have all (i : Fin 6) : r ≤ ‖w - u i‖ := by
    rw [← dist_eq_norm_sub]
    exact (no _ (by rw [← hu,entries]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))).le
  let s := Finset.univ.erase j
  have count : s.card = 5 := by simp [s]
  have b : r^5 ≤ ∏ i ∈ s, ‖w-u i‖ := by
    rw [← count,← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hr.le) (fun i _ => all i)
  have total : 1/2 * r^5 ≤ ‖p.eval w‖ := by
    rw [entries_eval hp.1 hu,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_mul hj b (by positivity) (norm_nonneg _)
  linarith

def L : ℝ := ∑ i ∈ Finset.range 5, (21:ℝ)^i

theorem L_pos : 0 < L := by norm_num [L,Finset.sum_range_succ]

theorem eval_diff (hp : Sext p) (hq : Sext q) {w : ℂ} (hw : ‖w‖ ≤ 21) :
    ‖p.eval w - q.eval w‖ ≤ L * dist (vec p) (vec q) := by
  have eq : p.eval w - q.eval w = ∑ i ∈ Finset.range 5, w^i*(p.coeff i-q.coeff i) := by
    conv_lhs => rw [Sextic.expand p hp,Sextic.expand q hq]
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  rw [eq,L,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw i)
    (coord (Finset.mem_range.mp hi)) (norm_nonneg _) (by positivity)

theorem join_price (hp : Sext p) (hq : Sext q) (bp : Inside p 1) (bq : Inside q 1)
    (t : Segment) {w : ℂ} (hw : w ∈ (join p q t).roots) :
    ‖p.eval w‖ ≤ L * dist (vec p) (vec q) := by
  have h : (join p q t).eval w = 0 := isRoot_of_mem_roots hw
  rw [join,eval_add,eval_mul,eval_mul,eval_C,eval_C] at h
  have e : p.eval w = (t.val:ℂ)*(p.eval w - q.eval w) := by linear_combination h
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
    (eval_diff hp hq (join_bound hp hq bp bq t _ hw))

end Inverse
