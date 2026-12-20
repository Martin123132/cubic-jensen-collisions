import TripleCover

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

def vand (x y z : ℂ) := (x-y)^2 * (x-z)^2 * (y-z)^2

def tri (x y z : ℂ) : ℂ[X] := (X-C x)*((X-C y)*(X-C z))

theorem tri_discr (x y z : ℂ) : (tri x y z).discr = vand x y z := by
  have hm : (tri x y z).Monic := (monic_X_sub_C _).mul
    ((monic_X_sub_C _).mul (monic_X_sub_C _))
  have hf : factor (tri x y z) 1 x y z := by simp [factor,tri]
  obtain ⟨hd,he⟩ := result_three hf hm.ne_zero
  rw [natDegree_one,add_zero] at hd
  have hp : 0 < (tri x y z).degree := natDegree_pos_iff_degree_pos.mp (by omega)
  rw [natDegree_derivative,resultant_deriv hp,hm.leadingCoeff,val_three hf,hd,
    natDegree_one,resultant_one_left] at he
  norm_num [vand] at he ⊢
  exact he

theorem vand_cube (x y z b : ℂ) (h : Apart x y z)
    (ex : x^3 = b) (ey : y^3 = b) (ez : z^3 = b) :
    vand x y z = -27*b^2 := by
  have aux (u v : ℂ) (hu : u^3 = b) (hv : v^3 = b) (ne : u ≠ v) :
      u^2+u*v+v^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination hu-hv
  have e := aux x y ex ey h.1
  have e' := aux x z ex ez h.2.1
  have s : x+y+z = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.2.2)
    linear_combination e-e'
  have f : (x-y)*(x-z) = 3*x^2 := by linear_combination (y-x)*s-e
  have g : (y-x)*(y-z) = 3*y^2 := by linear_combination (x-y)*s-e
  have l : (z-x)*(z-y) = 3*z^2 := by linear_combination (x-z)*s-e'
  have pr : x*y*z = b := by linear_combination x*y*s - x*e + ex
  calc
    _ = -(((x-y)*(x-z))*((y-x)*(y-z))*((z-x)*(z-y))) := by unfold vand; ring
    _ = -27*(x*y*z)^2 := by rw [f,g,l]; ring
    _ = _ := by rw [pr]

def localDisc (v : ℂ) (f g h : ℂ → ℂ) (s : ℂ) :=
  (tri (root v f s) (root v g s) (root v h s)).discr

theorem coefficient_law {m : ℕ} {v r a : ℂ} {f g h : ℂ → ℂ}
    (hf : Track m v r a f) (hg : Track m v r a g) (hh : Track m v r a h)
    (hd : Apart (f 0) (g 0) (h 0)) :
    Tendsto (fun s => localDisc v f g h s / s^4) (𝓝[≠] 0) (𝓝 (-27*(coeff r)^2)) := by
  let V (t : ℂ) := vand (f t) (g t) (h t)
  have cf := hf.analytic.continuousAt
  have cg := hg.analytic.continuousAt
  have ch := hh.analytic.continuousAt
  have hc : ContinuousAt V 0 := by unfold V vand; fun_prop
  rw [← vand_cube _ _ _ _ hd hf.cube hg.cube hh.cube]
  apply ((hc.tendsto.mono_left nhdsWithin_le_nhds).comp cover_lim).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change V (cover s) = localDisc v f g h s / s^4
  rw [eq_div_iff (pow_ne_zero 4 (show s ≠ 0 from hs)),localDisc,tri_discr]
  have e : s^4 = (cover s)^12 := by rw [show 12 = 3*4 by rfl,pow_mul,cover_cube]
  rw [e]
  simp only [V,vand,root,loc]
  ring

#print axioms coefficient_law

end CubicAppell.Triple
