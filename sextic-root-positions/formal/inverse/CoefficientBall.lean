import DiscMatch
import Points
import Mathlib.Analysis.Polynomial.MahlerMeasure

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing Sextic Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def Inside (p : ℂ[X]) (R : ℝ) := ∀ z ∈ p.roots, ‖z‖ ≤ R

def vec (p : ℂ[X]) : ℂ × ℂ × ℂ × ℂ × ℂ :=
  (p.coeff 4,p.coeff 3,p.coeff 2,p.coeff 1,p.coeff 0)

variable {p q : ℂ[X]}

theorem measure_one (hp : Sext p) (b : Inside p 1) : p.mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hp.1.leadingCoeff,norm_one,one_mul]
  have eq : p.roots.map (fun a => max 1 ‖a‖) = p.roots.map (fun _ => (1:ℝ)) :=
    Multiset.map_congr rfl (fun a ha => max_eq_left (b a ha))
  rw [eq]
  simp

theorem coefficient_cap (hp : Sext p) (b : Inside p 1) {i : ℕ} (hi : i < 6) :
    ‖p.coeff i‖ ≤ 20 := by
  have a := norm_coeff_le_choose_mul_mahlerMeasure i p
  rw [hp.2.1,measure_one hp b,mul_one] at a
  apply a.trans
  interval_cases i <;> norm_num [Nat.choose]

theorem vec_bound (hp : Sext p) (b : Inside p 1) : ‖vec p‖ ≤ 20 := by
  simp only [vec,Prod.norm_def,max_le_iff]
  exact ⟨coefficient_cap hp b (by decide),coefficient_cap hp b (by decide),
    coefficient_cap hp b (by decide),coefficient_cap hp b (by decide),
    coefficient_cap hp b (by decide)⟩

theorem coord {i : ℕ} (hi : i < 5) :
    ‖p.coeff i - q.coeff i‖ ≤ dist (vec p) (vec q) := by
  rw [← dist_eq_norm_sub]
  simp only [vec,Prod.dist_eq]
  interval_cases i <;> simp [le_max_iff]

def join (p q : ℂ[X]) (t : Segment) :=
  C (1-(t.val:ℂ))*p + C (t.val:ℂ)*q

theorem first : join p q 0 = p := by simp [join]
theorem last : join p q 1 = q := by simp [join]

theorem join_cont (p q : ℂ[X]) (w : ℂ) :
    Continuous (fun t => (join p q t).eval w) := by
  simp only [join,eval_add,eval_mul,eval_C]
  fun_prop

theorem join_sext (hp : Sext p) (hq : Sext q) (t : Segment) : Sext (join p q t) := by
  have top (a : ℂ[X]) (h : Sext a) : a.coeff 6 = 1 := by rw [← h.2.1]; exact h.1.coeff_natDegree
  have hd : (join p q t).natDegree ≤ 6 := (natDegree_add_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans hp.2.1.le) ((natDegree_C_mul_le ..).trans hq.2.1.le))
  have c : (join p q t).coeff 6 = 1 := by
    rw [join,coeff_add,coeff_C_mul,coeff_C_mul,top p hp,top q hq]; ring
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd c,
    natDegree_eq_of_le_of_coeff_ne_zero hd (c ▸ one_ne_zero),
    by rw [join,coeff_add,coeff_C_mul,coeff_C_mul,hp.2.2,hq.2.2]; ring⟩

theorem join_bound (hp : Sext p) (hq : Sext q) (bp : Inside p 1) (bq : Inside q 1)
    (t : Segment) : Inside (join p q t) 21 := by
  have h := join_sext hp hq t
  have aux (i : ℕ) (hi : i < 6) : ‖(join p q t).coeff i‖ ≤ 20 := by
    have r := t.property
    rw [join,coeff_add,coeff_C_mul,coeff_C_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr r.2),abs_of_nonneg r.1]
    nlinarith [mul_le_mul_of_nonneg_left (coefficient_cap hp bp hi) (sub_nonneg.mpr r.2),
      mul_le_mul_of_nonneg_left (coefficient_cap hq bq hi) r.1]
  have H : (join p q t).cauchyBound ≤ 21 := by
    rw [cauchyBound,h.1.leadingCoeff,nnnorm_one,div_one,h.2.1]
    apply le_trans (b := (20:NNReal)+1) _ (by norm_num)
    apply add_le_add_left
    apply Finset.sup_le
    intro i hi
    exact_mod_cast aux i (Finset.mem_range.mp hi)
  intro w hw
  have e := (IsRoot.norm_lt_cauchyBound h.1.ne_zero ((mem_roots h.1.ne_zero).mp hw)).le.trans H
  exact_mod_cast e

end Inverse
