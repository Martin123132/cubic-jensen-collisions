import TimePolynomial
import JetSmooth

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

def spec (u : Tuple n) := record (src u)

theorem continuous_spec (t : ℂ) : Continuous (fun u : Tuple n => (spec u).eval t) := by
  simp only [spec,rec_eval,src_degree]
  unfold resultant
  apply continuous_const.mul
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split_ifs
    · exact (smooth_first t _).continuous
    · exact continuous_const
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split_ifs
    · exact (smooth_heat t _).continuous
    · exact continuous_const

theorem heat_degree (hn : 0 < n) (u : Tuple n) (t : ℂ) :
    (heat t (src u)).natDegree = n :=
  (degree_heat _ (by rw [src_degree]; exact hn)).trans (src_degree _)

theorem hot_monic (hn : 0 < n) (u : Tuple n) (t : ℂ) :
    (heat t (src u)).Monic := heat_monic (by rwa [src_degree]) (src_monic _) t

theorem derivative_product (hn : 0 < n) (u : Tuple n) (t : ℂ) :
    (spec u).eval t = (-1:ℂ)^count n *
      ((heat t (src u)).roots.map (fun x => slope u (t,x))).prod := by
  have h := resultant_eq_prod_eval (heat t (src u)) _ _ (natDegree_derivative_le (heat t (src u)))
    (IsAlgClosed.splits _)
  rw [heat_degree hn,(hot_monic hn u t).leadingCoeff,one_pow,one_mul] at h
  rw [spec,rec_eval,src_degree,h]
  rfl

theorem extract (hn : 0 < n) {u : Tuple n} {t : ℂ} (h : (spec u).eval t = 0) :
    ∃ x : ℂ, val u (t,x) = 0 ∧ slope u (t,x) = 0 := by
  rw [derivative_product hn] at h
  have z := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨x,hx,hz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp z)
  exact ⟨x,(mem_roots (hot_monic hn u t).ne_zero).mp hx,hz⟩

theorem eval_scaled (hn : 0 < n) (u : Tuple n) {c : ℂ} (hc : c ≠ 0) (t : ℂ) :
    heat (c^2*t) (src (c • u)) = (heat t (src u)).scaleRoots c := by
  apply Polynomial.funext
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = c*y := ⟨x/c,(mul_div_cancel₀ _ hc).symm⟩
  rw [scaleRoots_eval_mul,heat_degree hn]
  exact val_scale u c (t,y)

theorem spec_scale (hn : 0 < n) (u : Tuple n) {c : ℂ} (hc : c ≠ 0) (t : ℂ) :
    (spec (c • u)).eval (c^2*t) = c^(n*(n-1)) * (spec u).eval t := by
  obtain ⟨a,ha⟩ := Timing.enumerate (heat t (src u)).roots
    ((splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans (heat_degree hn u t))
  rw [derivative_product hn,derivative_product hn,eval_scaled hn u hc,
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hc),← ha]
  have hp : (∏ i, slope (c • u) (c^2*t,c*a i)) =
      c^(n*(n-1)) * ∏ i, slope u (t,a i) := by
    simp_rw [show ∀ i, slope (c • u) (c^2*t,c*a i) =
      c^(n-1) * slope u (t,a i) from fun i => slope_scale hn u hc (t,a i)]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← pow_mul,Nat.mul_comm (n-1)]
  rw [entries,Multiset.map_map,Multiset.map_map,Multiset.map_map]
  change (-1:ℂ)^count n * (∏ i, slope (c • u) (c^2*t,c*a i)) =
    c^(n*(n-1)) * ((-1:ℂ)^count n * ∏ i, slope u (t,a i))
  rw [hp,mul_left_comm]

end Forward
