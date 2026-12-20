import TripleSpatial

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem three (b : ℂ) (hb : b ≠ 0) :
    ∃ x y z : ℂ, Apart x y z ∧ x^3 = b ∧ y^3 = b ∧ z^3 = b := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < 3 by decide)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (show 0 < 2 by decide)
  have hn : x ≠ 0 := fun h => hb (by rw [← hx,h]; norm_num)
  let j := (u-1)/2
  let l := (-u-1)/2
  have ej : j^2+j+1 = 0 := by unfold j; linear_combination hu/4
  have el : l^2+l+1 = 0 := by unfold l; linear_combination hu/4
  have aux (y : ℂ) (hy : y^2+y+1=0) : x ≠ x*y ∧ (x*y)^3 = b := by
    constructor
    · intro h
      have he : y = 1 := mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)
      rw [he] at hy
      norm_num at hy
    · rw [mul_pow,hx,show y^3 = 1 by linear_combination (y-1)*hy,mul_one]
  refine ⟨x,x*j,x*l,⟨(aux j ej).1,(aux l el).1,?_⟩,hx,(aux j ej).2,(aux l el).2⟩
  intro h
  have e := mul_left_cancel₀ hn h
  unfold j l at e
  have hz : u = 0 := by linear_combination e
  rw [hz] at hu
  norm_num at hu

def coeff (r : ℂ) := -9/(2048*r^2)

theorem coeff_ne {r : ℂ} (h : r ≠ 0) : coeff r ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ h))

/-- The heat branch and its spatial witness on the cubic cover. -/
structure Track (m : ℕ) (v r a : ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  cube : (f 0)^3 = coeff r
  witness : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g 0)^3 = -3/(16*r) ∧ f 0 = -(g 0)^2/2 ∧
    ∀ᶠ t in 𝓝 0, (F m (loc v 2 f t) (r+t^3)).eval (a+t*g t) = 0 ∧
      (F m (loc v 2 f t) (r+t^3)).derivative.eval (a+t*g t) = 0

variable {m : ℕ} {v r a : ℂ}

theorem track (hit : Hit m v r a) (y : ℂ) (hy : y^3 = -3/(16*r)) :
    ∃ f, Track m v r a f ∧ f 0 = -(y^2)/2 := by
  obtain ⟨f,g,hf,hg,ef,eg,he⟩ := heat_lift hit y hy
  refine ⟨f,⟨hf,?_,g,hg,by rw [eg,hy],by rw [eg,ef],he⟩,ef⟩
  rw [ef,show (-(y^2)/2)^3 = -(y^3)^2/8 by ring,hy,coeff]
  have hr := hit.regular.1
  field_simp
  ring

def heats (m : ℕ) (r t : ℂ) := D m (r+t^3)

theorem heat_cluster (hit : Hit m v r a) :
    ∃ f g h, Track m v r a f ∧ Track m v r a g ∧ Track m v r a h ∧
      Cluster (heats m r) v 2 f g h := by
  have hn : -3/(16*r) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hit.regular.1)
  obtain ⟨x,y,z,hab,hx,hy,hz⟩ := three _ hn
  obtain ⟨f,hf,ef⟩ := track hit x hx
  obtain ⟨g,hg,eg⟩ := track hit y hy
  obtain ⟨h,hh,eh⟩ := track hit z hz
  have aux (s u : ℂ) (hs : s^3 = -3/(16*r)) (hu : u^3 = -3/(16*r)) (ne : s ≠ u) :
      -(s^2)/2 ≠ -(u^2)/2 := by
    intro he
    have e : s^2 = u^2 := by linear_combination -2*he
    have en : u ≠ 0 := fun h => hn (by rw [← hu,h]; norm_num)
    apply ne
    apply mul_right_cancel₀ (pow_ne_zero 2 en)
    linear_combination hs-hu-s*e
  have root (l : ℂ → ℂ) (ht : Track m v r a l) :
      ∀ᶠ t in 𝓝 0, (heats m r t).eval (loc v 2 l t) = 0 := by
    obtain ⟨b,_,_,_,hb⟩ := ht.witness
    exact hb.mono (fun t ht' => D_root m hit.degree _ _ _ ht'.1 ht'.2)
  refine ⟨f,g,h,hf,hg,hh,by decide,hf.analytic.continuousAt,hg.analytic.continuousAt,
    hh.analytic.continuousAt,?_,(root f hf).and ((root g hg).and (root h hh))⟩
  rw [ef,eg,eh]
  exact ⟨aux _ _ hx hy hab.1,aux _ _ hx hz hab.2.1,aux _ _ hy hz hab.2.2⟩

#print axioms heat_cluster

end CubicAppell.Triple
