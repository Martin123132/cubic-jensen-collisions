import Jumps

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def flag (f g : ℝ → ℝ) (x : ℝ) : ℤ :=
  if f x = 0 ∨ f x*g x < 0 then 1 else 0

theorem flag_one {f g : ℝ → ℝ} {x : ℝ} (h : f x*g x < 0) : flag f g x = 1 := by
  simp [flag,h]

theorem flag_zero {f g : ℝ → ℝ} {x : ℝ} (h : 0 < f x*g x) : flag f g x = 0 := by
  have hn : f x ≠ 0 := left_ne_zero_of_mul h.ne'
  simp [flag,hn,h.not_gt]

theorem change_sign {f : ℝ → ℝ} {x c : ℝ} (hd : HasDerivAt f c x)
    (hz : f x = 0) (hc : 0 < c) :
    (∀ᶠ y in 𝓝[<] x, f y < 0) ∧ (∀ᶠ y in 𝓝[>] x, 0 < f y) := by
  have he := hd.tendsto_slope.eventually (Ioi_mem_nhds hc)
  rw [← nhdsLT_sup_nhdsGT,Filter.eventually_sup] at he
  simp only [slope_def_field,hz,sub_zero] at he
  constructor
  · filter_upwards [he.1,self_mem_nhdsWithin] with y h hy
    have hu : y-x < 0 := sub_neg.mpr hy
    have hv := mul_neg_of_pos_of_neg h hu
    rwa [div_mul_cancel₀ _ hu.ne] at hv
  · filter_upwards [he.2,self_mem_nhdsWithin] with y h hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp h

theorem flag_jump {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (ha : f x = 0 → 0 < a*g x) (hb : g x = 0 → f x*b < 0) :
    Jump (flag f g) x ((if g x = 0 then 1 else 0) - (if f x = 0 then 1 else 0)) := by
  have hd := hf.mul hg
  by_cases hz : f x = 0
  · have hn := right_ne_zero_of_mul (ha hz).ne'
    obtain ⟨hl,hr⟩ := change_sign hd (by simp [hz]) (by simpa [hz] using ha hz)
    constructor
    · filter_upwards [hl] with y hy
      rw [flag_one hy]; simp [flag,hz]
    · filter_upwards [hr] with y hy
      rw [flag_zero hy]; simp [flag,hz,hn]
  by_cases hw : g x = 0
  · obtain ⟨hl,hr⟩ := change_sign hd.neg (by simp [hw]) (by simpa [hw] using hb hw)
    constructor
    · filter_upwards [hl] with y hy
      rw [flag_zero (neg_neg_iff_pos.mp hy)]; simp [flag,hz,hw]
    · filter_upwards [hr] with y hy
      rw [flag_one (neg_pos.mp hy)]; simp [flag,hz,hw]
  have he : ∀ᶠ y in 𝓝 x, flag f g y = flag f g x := by
    rcases lt_or_gt_of_ne (mul_ne_zero hz hw) with h|h
    · filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds h)] with y hy
      exact (flag_one hy).trans (flag_one h).symm
    · filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      exact (flag_zero hy).trans (flag_zero h).symm
  simp only [hw,hz,↓reduceIte,sub_self,Jump,add_zero]
  exact ⟨he.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds⟩

#print axioms flag_jump
end CubicAppell.Census
