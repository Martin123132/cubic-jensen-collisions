import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp

/- The coordinate map has identity derivative, even when the multiplier varies. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

abbrev Plane := ℂ × ℂ
abbrev unitMap := ContinuousLinearEquiv.refl ℂ Plane

def coord (a : ℂ) (H : Plane → ℂ) (p : Plane) : ℂ :=
  (p.2-a)*Complex.sqrt (H p)

def chart (a : ℂ) (H : Plane → ℂ) (p : Plane) : Plane :=
  (p.1,coord a H p)

theorem coord_sq (a : ℂ) (H : Plane → ℂ) (p : Plane) :
    coord a H p ^ 2 = (p.2-a)^2 * H p := by
  unfold coord
  rw [mul_pow]
  by_cases h : H p = 0
  · simp [h]
  · rw [sqrt_eq_exp h,pow_two (Complex.exp _),← Complex.exp_add,
      add_halves,Complex.exp_log h]

theorem chart_deriv {q a : ℂ} {H : Plane → ℂ} (h : AnalyticAt ℂ H (q,a))
    (e : H (q,a) = 1) :
    HasStrictFDerivAt (chart a H) (unitMap : Plane →L[ℂ] Plane) (q,a) := by
  have hs := (Complex.hasStrictDerivAt_sqrt (z := H (q,a))
    (by rw [e]; exact Complex.one_mem_slitPlane)).comp_hasStrictFDerivAt (q,a)
    h.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (coord a H) (ContinuousLinearMap.snd ℂ ℂ ℂ) (q,a) := by
    have k := ((hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (q,a))).sub_const a).mul hs
    simp only [Function.comp_apply, e, Complex.sqrt_one, sub_self, one_smul] at k
    change HasStrictFDerivAt (coord a H)
      ((0:ℂ) • (((1:ℂ) ^ (-1 / 2 : ℂ) / 2) • fderiv ℂ H (q,a)) +
        ContinuousLinearMap.snd ℂ ℂ ℂ) (q,a) at k
    have aux (D : Plane →L[ℂ] ℂ) :
        (0:ℂ) • D + ContinuousLinearMap.snd ℂ ℂ ℂ = ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext
      intro y
      simp
    rw [aux] at k
    exact k
  exact hasStrictFDerivAt_fst.prodMk h2

def time (q s : ℂ) : ℂ := q - s^2/2

theorem time_zero (q : ℂ) : time q 0 = q := by simp [time]

theorem time_neg (q s : ℂ) : time q (-s) = time q s := by simp [time]

theorem time_deriv (q : ℂ) : HasDerivAt (time q) 0 0 := by
  have h := (hasDerivAt_const (0:ℂ) q).sub
    (((hasDerivAt_id' (0:ℂ)).pow 2).div_const 2)
  simp at h
  exact h

/-- Lift the parabola and keep an inverse on a full neighbourhood. -/
theorem inverse_curve {q a : ℂ} {H : Plane → ℂ} (h : AnalyticAt ℂ H (q,a))
    (e : H (q,a) = 1) :
    ∃ b : ℂ → ℂ, b 0 = a ∧ HasDerivAt b 1 0 ∧
      (∀ᶠ s in 𝓝 0, coord a H (time q s,b s) = s) ∧
      (∀ᶠ p : Plane in 𝓝 (q,a), p.1 = time q (coord a H p) → p.2 = b (coord a H p)) := by
  have hd := chart_deriv h e
  let g := hd.localInverse _ unitMap _
  let path := fun s => (time q s,s)
  have hp : HasDerivAt path (0,1) 0 := (time_deriv q).prodMk (hasDerivAt_id' 0)
  have hz : path 0 = chart a H (q,a) := by simp [chart,path,time,coord]
  have hg : HasStrictFDerivAt g (unitMap : Plane →L[ℂ] Plane) (path 0) := by
    rw [hz]
    exact hd.to_localInverse
  refine ⟨fun s => (g (path s)).2,?_,?_,?_,?_⟩
  · change (g (path 0)).2 = a
    rw [hz]
    exact congrArg Prod.snd hd.localInverse_apply_image
  · exact hg.snd.hasFDerivAt.comp_hasDerivAt 0 hp
  · have ht := hp.continuousAt.tendsto
    rw [hz] at ht
    filter_upwards [ht.eventually hd.eventually_right_inverse] with s hs
    have f : (g (path s)).1 = time q s := congrArg Prod.fst hs
    have k : coord a H (g (path s)) = s := congrArg Prod.snd hs
    rw [← f]
    exact k
  · filter_upwards [hd.eventually_left_inverse] with p hp'
    intro he
    have k : path (coord a H p) = chart a H p := Prod.ext he.symm rfl
    rw [k]
    exact congrArg Prod.snd hp'.symm

#print axioms inverse_curve
end CubicAppell.Split
