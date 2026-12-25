import Mathlib.Order.Filter.FilterProduct
import Dominant
import FinitePart
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology
variable {K : Type} [RCLike K]
theorem scaleOne (a : FiniteG K) (m : ℕ) (hm : m ≠ 0) :
    ∃ z x : FiniteG K, a = z^m*x ∧ residue K x ≠ 0 := by
  obtain ⟨g,hg⟩ := rep a
  let v (u : K) := (↑(‖u‖^((m:ℝ)⁻¹)) : K)
  let w (u : K) := if u = 0 then 1 else u/(↑‖u‖ : K)
  have hw (u : K) : ‖w u‖ = 1 := by
    by_cases h : u = 0
    · simp [w,h]
    simp [w,h,norm_div]
  have hv : Tendsto (v ∘ g) U (𝓝 (v (residue K a))) := by
    have vc : Continuous v := by unfold v;fun_prop (disch := positivity)
    exact (vc.tendsto _).comp (repLimit hg)
  let z : FiniteG K := ⟨((v ∘ g : ℕ → K) : Ambient K),⟨_,Germ.coe_tendsto.mpr hv⟩⟩
  let x : FiniteG K := ⟨_,bddMem (w ∘ g) (Eventually.of_forall fun i => (hw (g i)).le)⟩
  refine ⟨z,x,Subtype.ext ?_,?_⟩
  · change a.val = ((v ∘ g : ℕ → K) : Ambient K)^m*((w ∘ g : ℕ → K) : Ambient K)
    rw [hg]
    apply (Germ.coe_eq (f := g) (g := (v ∘ g)^m*(w ∘ g))).mpr
    filter_upwards with i
    simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,v,← RCLike.ofReal_pow,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hm]
    by_cases h : g i = 0
    · simp [h]
    have hn : (↑‖g i‖ : K) ≠ 0 := by simp [h]
    simp [w,h];field_simp
  · have hx := (repLimit (a:=x) (x:=w ∘ g) rfl).norm
    have hh : ‖residue K x‖ = 1 := tendsto_nhds_unique hx
      ((tendsto_const_nhds (x := (1:ℝ))).congr (fun i => (hw (g i)).symm))
    exact norm_ne_zero_iff.mp (by rw [hh];norm_num)

section
variable {R L : Type} [CommRing R] [IsDomain R] [Field L] [CharZero L]
variable (f : R →+* L) [pl : Place f]

include f pl

theorem choose7 (x1 x2 x3 x4 x5 x6 x7 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ T ∣ x4 ∧ T ∣ x5 ∧ T ∣ x6 ∧ T ∣ x7 ∧ (x1 = T ∨ x2 = T ∨ x3 = T ∨ x4 = T ∨ x5 = T ∨ x6 = T ∨ x7 = T) := by
  obtain ⟨t,d1,d2,d3,d4,d5,d6,g⟩ := choose6 f x1 x2 x3 x4 x5 x6
  rcases Place.total (f:=f) t x7 with h|h
  · exact ⟨t,d1,d2,d3,d4,d5,d6,h,by tauto⟩
  · exact ⟨x7,h.trans d1,h.trans d2,h.trans d3,h.trans d4,h.trans d5,h.trans d6,dvd_refl _,by tauto⟩

theorem choose8 (x1 x2 x3 x4 x5 x6 x7 x8 : R) :
    ∃ T : R, T ∣ x1 ∧ T ∣ x2 ∧ T ∣ x3 ∧ T ∣ x4 ∧ T ∣ x5 ∧ T ∣ x6 ∧ T ∣ x7 ∧ T ∣ x8 ∧ (x1 = T ∨ x2 = T ∨ x3 = T ∨ x4 = T ∨ x5 = T ∨ x6 = T ∨ x7 = T ∨ x8 = T) := by
  obtain ⟨t,d1,d2,d3,d4,d5,d6,d7,g⟩ := choose7 f x1 x2 x3 x4 x5 x6 x7
  rcases Place.total (f:=f) t x8 with h|h
  · exact ⟨t,d1,d2,d3,d4,d5,d6,d7,h,by tauto⟩
  · exact ⟨x8,h.trans d1,h.trans d2,h.trans d3,h.trans d4,h.trans d5,h.trans d6,h.trans d7,dvd_refl _,by tauto⟩
end

theorem scaleBoth (a b c d A B C D : FiniteG K) :
    ∃ z x y u v X Y U V : FiniteG K, a=z^3*x ∧ b=z^4*y ∧ c=z^5*u ∧ d=z^6*v ∧
      A=z^3*X ∧ B=z^4*Y ∧ C=z^5*U ∧ D=z^6*V ∧
      (residue K x ≠ 0 ∨ residue K y ≠ 0 ∨ residue K u ≠ 0 ∨ residue K v ≠ 0 ∨
       residue K X ≠ 0 ∨ residue K Y ≠ 0 ∨ residue K U ≠ 0 ∨ residue K V ≠ 0) := by
  obtain ⟨za,xa,ga,ha⟩ := scaleOne a 3 (by decide)
  obtain ⟨zb,xb,gb,hb⟩ := scaleOne b 4 (by decide)
  obtain ⟨zc,xc,gc,hc⟩ := scaleOne c 5 (by decide)
  obtain ⟨zd,xd,gd,hd⟩ := scaleOne d 6 (by decide)
  obtain ⟨zA,xA,gA,hA⟩ := scaleOne A 3 (by decide)
  obtain ⟨zB,xB,gB,hB⟩ := scaleOne B 4 (by decide)
  obtain ⟨zC,xC,gC,hC⟩ := scaleOne C 5 (by decide)
  obtain ⟨zD,xD,gD,hD⟩ := scaleOne D 6 (by decide)
  obtain ⟨z,da,db,dc,dd,dA,dB,dC,dD,g⟩ := choose8 (residue K) za zb zc zd zA zB zC zD
  by_cases hz : z = 0
  · subst z
    simp only [zero_dvd_iff] at da db dc dd dA dB dC dD
    subst za zb zc zd zA zB zC zD
    exact ⟨0,xa,xb,xc,xd,xA,xB,xC,xD,ga,gb,gc,gd,gA,gB,gC,gD,Or.inl ha⟩
  obtain ⟨wa,rfl⟩ := da
  obtain ⟨wb,rfl⟩ := db
  obtain ⟨wc,rfl⟩ := dc
  obtain ⟨wd,rfl⟩ := dd
  obtain ⟨wA,rfl⟩ := dA
  obtain ⟨wB,rfl⟩ := dB
  obtain ⟨wC,rfl⟩ := dC
  obtain ⟨wD,rfl⟩ := dD
  refine ⟨z,wa^3*xa,wb^4*xb,wc^5*xc,wd^6*xd,wA^3*xA,wB^4*xB,wC^5*xC,wD^6*xD,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ga,mul_pow,mul_assoc]
  · rw [gb,mul_pow,mul_assoc]
  · rw [gc,mul_pow,mul_assoc]
  · rw [gd,mul_pow,mul_assoc]
  · rw [gA,mul_pow,mul_assoc]
  · rw [gB,mul_pow,mul_assoc]
  · rw [gC,mul_pow,mul_assoc]
  · rw [gD,mul_pow,mul_assoc]
  have one (w : FiniteG K) (h : z*w=z) : w=1 := mul_left_cancel₀ hz (h.trans (mul_one z).symm)
  rcases g with g|g|g|g|g|g|g|g <;> rw [one _ g] <;> simp [ha,hb,hc,hd,hA,hB,hC,hD]
end S4
