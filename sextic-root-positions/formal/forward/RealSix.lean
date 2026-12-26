import SharpModel
import RealShift

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


def realSix (c h : ℝ) : ℝ[X] :=
  X^6 - C 15*X^4 + C 45*X^2 - C 15 + (C (h^5)*X + C (h^6*c))

theorem real_id (c h : ℝ) :
    (realSix c h).map (algebraMap ℝ ℂ) = input 6 1 (c:ℂ) h := by
  apply Polynomial.funext
  intro z
  unfold input perturb origin coord
  rw [heat,natDegree_X_pow,eval_add,mono_eval (-1) z 6 le_rfl]
  norm_num [realSix,J,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,eval_add,eval_sub,eval_mul,
    eval_pow,eval_X,eval_C,Complex.coe_algebraMap]
  ring

theorem fix_coeffs (c h : ℝ) :
    (input 6 1 (c:ℂ) h).coeff 5 = 0 ∧ (input 6 1 (c:ℂ) h).coeff 4 = -15 := by
  rw [← real_id]
  simp only [coeff_map,realSix,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
  norm_num

theorem signs (c x : ℝ) (h : (realSix c 0).eval x ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < (realSix c 0).eval x * (realSix c u).eval x := by
  have cc : Continuous (fun u => (realSix c 0).eval x * (realSix c u).eval x) := by
    simp only [realSix,eval_add,eval_sub,eval_mul,eval_C]
    fun_prop
  exact (cc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds (mul_self_pos.mpr h))

theorem real_roots (c : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), Sextic.SixReal (realSix c h) := by
  filter_upwards [signs c (-4) (by norm_num [realSix]),
    signs c (-2) (by norm_num [realSix]),
    signs c (-1) (by norm_num [realSix]),
    signs c (0) (by norm_num [realSix]),
    signs c (1) (by norm_num [realSix]),
    signs c (2) (by norm_num [realSix]),
    signs c (4) (by norm_num [realSix])] with h s t u v w y z
  have pos (x : ℝ) (a : 0 < (realSix c 0).eval x)
      (b : 0 < (realSix c 0).eval x * (realSix c h).eval x) :=
    pos_of_mul_pos_right b a.le
  have neg (x : ℝ) (a : (realSix c 0).eval x < 0)
      (b : 0 < (realSix c 0).eval x * (realSix c h).eval x) :=
    ((mul_pos_iff.mp b).resolve_left (fun k => (not_lt_of_ge a.le) k.1)).2
  have h0 := pos (-4) (by norm_num [realSix]) s
  have h1 := neg (-2) (by norm_num [realSix]) t
  have h2 := pos (-1) (by norm_num [realSix]) u
  have h3 := neg (0) (by norm_num [realSix]) v
  have h4 := pos (1) (by norm_num [realSix]) w
  have h5 := neg (2) (by norm_num [realSix]) y
  have h6 := pos (4) (by norm_num [realSix]) z
  obtain ⟨x0,l0,e0⟩ := Sextic.falling _ (by norm_num) h0 h1
  obtain ⟨x1,l1,e1⟩ := Sextic.rising _ (by norm_num) h1 h2
  obtain ⟨x2,l2,e2⟩ := Sextic.falling _ (by norm_num) h2 h3
  obtain ⟨x3,l3,e3⟩ := Sextic.rising _ (by norm_num) h3 h4
  obtain ⟨x4,l4,e4⟩ := Sextic.falling _ (by norm_num) h4 h5
  obtain ⟨x5,l5,e5⟩ := Sextic.rising _ (by norm_num) h5 h6
  exact ⟨x0,x1,x2,x3,x4,x5,l0.2.trans l1.1,l1.2.trans l2.1,l2.2.trans l3.1,
    l3.2.trans l4.1,l4.2.trans l5.1,e0,e1,e2,e3,e4,e5⟩

end Sharp
