import Degree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Inverse

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

abbrev Space := ℂ × ℂ × ℂ
def axis (r : ℂ) : Space := (r,0,0)
def e : Space := (1,0,0)
def u : Space := (0,1,0)
def w : Space := (0,0,1)

theorem decomp (L : Space →L[ℂ] Space) (t : Space) :
    L t = t.1 • L e + t.2.1 • L u + t.2.2 • L w := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  congr 1
  ext <;> simp [e,u,w]

/-- The other entries in the last row are immaterial. -/
theorem invert (L : Space →L[ℂ] Space) (b : ℂ) (hb : b ≠ 0)
    (h0 : ∀ t, (L t).1 = t.1) (h1 : (L u).2.1 = b)
    (h2 : (L w).2.1 = 0) (h3 : (L w).2.2 = b) :
    ∃ A : Space ≃L[ℂ] Space, (A : Space →L[ℂ] Space) = L := by
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    change L t = 0 at ht
    have hr : t.1 = 0 := by rw [← h0,ht]; rfl
    rw [decomp L t,hr,zero_smul,zero_add] at ht
    have hq := congrArg (fun z : Space => z.2.1) ht
    simp [h1,h2,hb] at hq
    rw [hq,zero_smul,zero_add] at ht
    have hx := congrArg (fun z : Space => z.2.2) ht
    simp [h3,hb] at hx
    exact Prod.ext hr (Prod.ext hq hx)
  have hs : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hs,rfl⟩

theorem axial_inverse (G : Space → Space) (z : Space) (hz : G z = 0)
    (hG : ContDiffAt ℂ ⊤ G z) (L : Space →L[ℂ] Space) (hd : HasFDerivAt G L z)
    (b c : ℂ) (hb : b ≠ 0) (h0 : ∀ t, (L t).1 = t.1)
    (h1 : (L u).2.1 = b) (h2 : (L w).2.1 = 0) (h3 : (L w).2.2 = b)
    (h4 : (L e).2.1 = -c*b) :
    ∃ Z : ℂ → Space, AnalyticAt ℂ Z 0 ∧ Z 0 = z ∧
      (∀ᶠ r in 𝓝 0, G (Z r) = axis r) ∧ HasDerivAt (fun r => (Z r).2.1) c 0 ∧
      (∀ᶠ y in 𝓝 z, ∀ r, G y = axis r → y = Z r) := by
  obtain ⟨A,hA⟩ := invert L b hb h0 h1 h2 h3
  have hD : HasFDerivAt G (A : Space →L[ℂ] Space) z := hA.symm ▸ hd
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hG.hasStrictFDerivAt' hD hn
  let I := hi.localInverse G A z
  have he : G z = axis 0 := hz
  have ha : AnalyticAt ℂ I (axis 0) := by
    rw [← he]
    exact (hG.to_localInverse hD hn).analyticAt
  have ht : HasDerivAt axis e 0 :=
    (hasDerivAt_id' (0:ℂ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have hZ : AnalyticAt ℂ (I ∘ axis) 0 :=
    ha.comp (show AnalyticAt ℂ axis 0 by unfold axis; fun_prop)
  have hi' : HasFDerivAt I (A.symm : Space →L[ℂ] Space) (axis 0) := by
    rw [← he]
    exact hi.to_localInverse.hasFDerivAt
  refine ⟨I ∘ axis,hZ,?_,?_,?_,?_⟩
  · change I (axis 0) = z
    rw [← he]; exact hi.localInverse_apply_image
  · have h := hi.eventually_right_inverse
    rw [he] at h
    exact ht.continuousAt.tendsto.eventually h
  · let v := A.symm e
    have hv : L v = e := by rw [← hA]; exact A.apply_symm_apply _
    have hr : v.1 = 1 := by rw [← h0,hv]; rfl
    rw [decomp L v,hr,one_smul] at hv
    have hq := congrArg (fun z : Space => z.2.1) hv
    change (L e).2.1 + v.2.1 * (L u).2.1 + v.2.2 * (L w).2.1 = 0 at hq
    rw [h4,h1,h2,mul_zero,add_zero] at hq
    have hvq : v.2.1 = c := by
      apply mul_right_cancel₀ hb
      linear_combination hq
    rw [← hvq]
    exact (hi'.comp_hasDerivAt 0 ht).snd.fst
  · filter_upwards [hi.eventually_left_inverse] with y hy
    intro r hr
    change y = I (axis r)
    rw [← hr]; exact hy.symm

end CubicAppell.Quartic
