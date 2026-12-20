import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Strictness across isolated derivative zeros; one-sided tail tests. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology Set

theorem rise {p : ℝ[X]} (hp : p ≠ 0) {f w : ℝ → ℝ} {u v : ℝ}
    (hd : ∀ x, HasDerivAt f (w x * (p.eval x)^2) x)
    (huv : u < v) (hw : ∀ x ∈ Ioo u v, 0 < w x) : f u < f v := by
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v) hf.continuous.continuousOn
      hf.differentiableOn
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonneg (hw x hx).le (sq_nonneg _)
  by_contra! he
  apply hp
  apply p.eq_zero_of_infinite_isRoot
  apply (Ioo_infinite huv).mono
  intro x hx
  have flat : f =ᶠ[𝓝 x] fun _ => f u := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy' := Ioo_subset_Icc_self hy
    exact le_antisymm ((hm hy' (right_mem_Icc.mpr huv.le) hy.2.le).trans he)
      (hm (left_mem_Icc.mpr huv.le) hy' hy.1.le)
  have hz : w x * (p.eval x)^2 = 0 := (hd x).unique
    ((hasDerivAt_const x (f u)).congr_of_eventuallyEq flat)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hw x hx).ne')

theorem fall {p : ℝ[X]} (hp : p ≠ 0) {f w : ℝ → ℝ} {u v : ℝ}
    (hd : ∀ x, HasDerivAt f (w x * (p.eval x)^2) x)
    (huv : u < v) (hw : ∀ x ∈ Ioo u v, w x < 0) : f v < f u := by
  have hn (x : ℝ) : HasDerivAt (fun z => -f z) (-w x * (p.eval x)^2) x := by
    rw [neg_mul]
    exact (hd x).neg
  have h := rise hp (f := fun z => -f z) (w := fun z => -w z) hn huv
    (fun x hx => neg_pos.mpr (hw x hx))
  exact neg_lt_neg_iff.mp h

theorem right_tail {c b : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hl : Tendsto (fun t => f (t/(2*c))) atTop (𝓝 0))
    (hd : ∀ u v, b ≤ u → u < v → f v < f u) : 0 < f b := by
  have h : 0 ≤ f (b+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop ((b+1)*(2*c))] with t ht
    exact (hd (b+1) _ (by linarith) ((lt_div_iff₀ (by positivity : 0 < 2*c)).mpr ht)).le
  exact h.trans_lt (hd _ _ le_rfl (by linarith))

theorem left_tail {c a : ℝ} {f : ℝ → ℝ} (hc : c < 0)
    (hl : Tendsto (fun t => f (t/(2*c))) atTop (𝓝 0))
    (hd : ∀ u v, v ≤ a → u < v → f v < f u) : f a < 0 := by
  have h : f (a-1) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop ((a-1)*(2*c))] with t ht
    exact (hd _ (a-1) (by linarith) ((div_lt_iff_of_neg (by linarith : 2*c < 0)).mpr ht)).le
  exact (hd _ _ le_rfl (by linarith : a-1 < a)).trans_le h

#print axioms rise
#print axioms right_tail
#print axioms left_tail
end CubicAppell.Boundary
