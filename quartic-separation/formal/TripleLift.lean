import TripleScale

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem solve (G H : Space → ℂ) (z y b : ℂ)
    (hg : ContDiff ℂ ⊤ G) (hh : ContDiff ℂ ⊤ H)
    (eg : G (0,z,y) = 0) (eh : H (0,z,y) = 0) (hb : b ≠ 0)
    (gz : HasDerivAt (fun t => G (0,t,y)) b z)
    (gy : HasDerivAt (fun t => G (0,z,t)) 0 y)
    (hy : HasDerivAt (fun t => H (0,z,t)) b y) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ f 0 = z ∧ g 0 = y ∧
      ∀ᶠ t in 𝓝 0, G (t,f t,g t) = 0 ∧ H (t,f t,g t) = 0 := by
  let T (t : Space) : Space := (t.1,G t,H t)
  let p : Space := (0,z,y)
  have hp : T p = 0 := by simp [T,p,eg,eh,Prod.mk_eq_zero]
  have hc : ContDiffAt ℂ ⊤ T p := (contDiff_fst.prodMk (hg.prodMk hh)).contDiffAt
  let L := fderiv ℂ T p
  have hl : HasFDerivAt T L p := (hc.differentiableAt (by simp)).hasFDerivAt
  have hl0 : ∀ t, (L t).1 = t.1 := by
    have eqn := hl.fst.unique (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt
    intro t
    exact DFunLike.congr_fun eqn t
  have hu : HasDerivAt (fun t : ℂ => ((0:ℂ),t,y)) u z :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hw : HasDerivAt (fun t : ℂ => ((0:ℂ),z,t)) w y :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have h1 : (L u).2.1 = b := (gz.unique (hl.comp_hasDerivAt_of_eq z hu rfl).snd.fst).symm
  have h2 : (L w).2.1 = 0 := (gy.unique (hl.comp_hasDerivAt_of_eq y hw rfl).snd.fst).symm
  have h3 : (L w).2.2 = b := (hy.unique (hl.comp_hasDerivAt_of_eq y hw rfl).snd.snd).symm
  obtain ⟨Z,hZ,ez,hcZ,_,_⟩ := axial_inverse T p hp hc L hl b (-(L e).2.1/b)
    hb hl0 h1 h2 h3 (by field_simp)
  refine ⟨fun t => (Z t).2.1,fun t => (Z t).2.2,hZ.contDiffAt.snd.fst.analyticAt,
    hZ.contDiffAt.snd.snd.analyticAt,by dsimp; rw [ez],by dsimp; rw [ez],?_⟩
  filter_upwards [hcZ] with t et
  have e0 : (Z t).1 = t := congrArg Prod.fst et
  have pair := congrArg Prod.snd et
  change (G (Z t),H (Z t)) = ((0:ℂ),(0:ℂ)) at pair
  have e1 : (t,(Z t).2.1,(Z t).2.2) = Z t := Prod.ext e0.symm rfl
  rw [e1]
  exact Prod.mk.inj pair

theorem simple (G : ℂ × ℂ → ℂ) (z b : ℂ)
    (hg : ContDiff ℂ ⊤ G) (eg : G (0,z) = 0) (hb : b ≠ 0)
    (gz : HasDerivAt (fun t => G (0,t)) b z) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧ ∀ᶠ t in 𝓝 0, G (t,f t) = 0 := by
  obtain ⟨f,_,hf,_,ef,_,eh⟩ := solve (fun t => G (t.1,t.2.1)) (fun t => b*t.2.2) z 0 b
    (hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))) (by fun_prop)
    eg (mul_zero _) hb gz (hasDerivAt_const (0:ℂ) (G (0,z))) (by simpa using (hasDerivAt_id' (0:ℂ)).const_mul b)
  exact ⟨f,hf,ef,eh.mono fun _ ht => ht.1⟩

variable {m : ℕ} {v r a : ℂ}

theorem heat_lift (hit : Hit m v r a) (y : ℂ) (hy : y^3 = -3/(16*r)) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ f 0 = -(y^2)/2 ∧ g 0 = y ∧
      ∀ᶠ t in 𝓝 0, (F m (v+t^2*f t) (r+t^3)).eval (a+t*g t) = 0 ∧
        (F m (v+t^2*f t) (r+t^3)).derivative.eval (a+t*g t) = 0 := by
  obtain ⟨G,H,s⟩ := rescale hit 1
  have hr := hit.regular.1
  have h0 : y ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at hy
    exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hr)) hy.symm
  let b := third (F m v r) a
  let z := -(y^2)/2
  have eg : G (0,z,y) = 0 := by
    rw [s.first]
    have ht := hit.identity
    change 16*r*push m v a r = -b at ht
    change b*(y^3/6+z*y)+1*push m v a r = 0
    unfold z
    field_simp at hy
    apply mul_left_cancel₀ hr
    linear_combination ht/16 - b*hy/48
  have eh : H (0,z,y) = 0 := by rw [s.second]; unfold z; ring
  have gz : HasDerivAt (fun t => G (0,t,y)) (b*y) z := by
    simp only [s.first]
    convert ((((hasDerivAt_id' z).mul_const y).const_add (y^3/6)).const_mul b).add_const
      (1*push m v a r) using 1 <;> first | rfl | ring
  have gy : HasDerivAt (fun t => G (0,z,t)) 0 y := by
    simp only [s.first]
    convert (((((hasDerivAt_pow 3 y).div_const 6).add
      ((hasDerivAt_id' y).const_mul z))).const_mul b).add_const (1*push m v a r) using 1 <;>
      first | rfl | (unfold z; norm_num; right; ring)
  have hy' : HasDerivAt (fun t => H (0,z,t)) (b*y) y := by
    simp only [s.second]
    convert (((hasDerivAt_pow 2 y).div_const 2).add_const z).const_mul b using 1 <;> first | rfl | norm_num
  obtain ⟨f,g,hf,hg,ef,eg',he⟩ := solve G H z y (b*y) s.smoothG s.smoothH eg eh
    (mul_ne_zero hit.nonzero h0) gz gy hy'
  refine ⟨f,g,hf,hg,ef,eg',?_⟩
  filter_upwards [he] with t ht
  exact ⟨by simpa [ht.1] using s.exactG t (f t) (g t),
    by simpa [ht.2] using s.exactH t (f t) (g t)⟩


theorem spatial_lift (hit : Hit m v r a) (y : ℂ) (hy : y^3+6*y = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = y ∧
      ∀ᶠ t in 𝓝 0, (F m (v+t^2) r).eval (a+t*g t) = 0 := by
  obtain ⟨G,H,s⟩ := rescale hit 0
  let b := third (F m v r) a
  have hn : y^2/2+1 ≠ 0 := by
    intro he
    have hz : y = 0 := by linear_combination hy/4 - y*he/2
    simp [hz] at he
  have e : G (0,1,y) = 0 := by
    rw [s.first]
    linear_combination third (F m v r) a * hy / 6
  have hd : HasDerivAt (fun u => G (0,1,u)) (b*(y^2/2+1)) y := by
    simp only [s.first,zero_mul,add_zero,one_mul]
    convert ((((hasDerivAt_pow 3 y).div_const 6).add (hasDerivAt_id' y))).const_mul b using 1 <;>
      first | rfl | (norm_num; left; ring)
  obtain ⟨g,hg,eg,he⟩ := simple (fun t => G (t.1,1,t.2)) y (b*(y^2/2+1))
    (s.smoothG.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    e (mul_ne_zero hit.nonzero hn) hd
  refine ⟨g,hg,eg,?_⟩
  filter_upwards [he] with t ht
  exact by simpa [ht] using s.exactG t 1 (g t)

#print axioms spatial_lift
#print axioms heat_lift

end CubicAppell.Triple
