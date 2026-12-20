import LeadingResidual
import Triple

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Leading
open Quartic Triple Polynomial Filter Topology
open scoped Classical

variable {m : ℕ} {v r a : ℂ}

/-- Delete the triple heat factor, retaining the original leading coefficient. -/
def R0 (m : ℕ) (v r : ℂ) := remainder (D m r) v

theorem degree_bound (hit : Hit m v r a) : 3 < (D m r).natDegree := by
  have hm : 4 ≤ m := by
    by_contra! h
    have hn := hit.regular.2
    exact hn (by simp [push,show m/4 = 0 by omega])
  rw [(fixed_degree _ _).1,Quartic.d]
  have hb := Nat.mul_le_mul hm (show 3 ≤ m-1 by omega)
  omega

set_option maxHeartbeats 650000 in
theorem separated_product {f g h : ℂ → ℂ} (c : Cluster (heats m r) v 2 f g h) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), (outer m).eval (r+s) =
      localDisc v f g h s * adjust (heats m r) v 2 f g h (cover s) := by
  filter_upwards [cover_lim.eventually c.division] with s hs
  have e := split_discr (show heats m r (cover s) ≠ 0 from D_ne _ _) hs
  rw [outer_eval]
  simpa only [heats,zero_pow,OfNat.ofNat_ne_zero,add_zero,cover_cube,localDisc,tri_discr,
    vand,Triple.root,adjust,normalizer,(fixed_degree _ _).1,(fixed_degree _ _).2] using e

/-- The full discriminant on the base, without a residual simplicity assumption. -/
theorem full_limit (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    Tendsto (fun s => (outer m).eval (r+s) / s^4) (𝓝[≠] 0)
      (𝓝 (-27*(Triple.coeff r)^2 * (R0 m v r).discr * ((R0 m v r).eval v)^6)) := by
  have hit := hit_iff.mpr ht
  have hi := (inner_order hit).2.mpr ha
  obtain ⟨f,g,h,hf,hg,hh,c⟩ := heat_cluster hit
  have hc := coefficient_law hf hg hh c.distinct
  have had := ((adjust_cont c (vary_q m r)).tendsto.mono_left nhdsWithin_le_nhds).comp cover_lim
  have hz : adjust (heats m r) v 2 f g h 0 =
      (R0 m v r).discr * (R0 m v r).eval v^6 := by
    have he : heats m r 0 = D m r := by simp [heats]
    rw [adjust_zero c (by rw [he]; exact D_ne _ _) (by rw [he]; exact hi)
      (by rw [he]; exact degree_bound hit),he]
    rfl
  rw [hz] at had
  rw [mul_assoc (-27*(Triple.coeff r)^2)]
  apply (hc.mul had).congr'
  filter_upwards [separated_product c] with s hs
  change localDisc v f g h s / s^4 * adjust (heats m r) v 2 f g h (cover s) =
    (outer m).eval (r+s)/s^4
  rw [hs,div_mul_eq_mul_div]

/-- This is the fourth Taylor coefficient, even if it is zero. -/
theorem full_coefficient (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    (taylor r (outer m)).coeff 4 =
      -27*(Triple.coeff r)^2 * (R0 m v r).discr * ((R0 m v r).eval v)^6 :=
  coefficient_from_limit _ _ _ (fourth_order m v r a ht ha).1 (full_limit m v r a ht ha)

theorem vanishing (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    ((taylor r (outer m)).coeff 4 = 0 ↔ regular (D m r) (R0 m v r) (D m r).natDegree = 0) ∧
    ((taylor r (outer m)).coeff 4 = 0 ↔ 4 < (outer m).rootMultiplicity r) := by
  have hit := hit_iff.mpr ht
  have hi := (inner_order hit).2.mpr ha
  obtain ⟨_,hq,hu⟩ := residual_facts (D_ne m r) hi
  have hn := coeff_ne hit.regular.1
  have hf : Triple.factor (D m r) (R0 m v r) v v v := by
    rw [R0,hq]
    exact (peel_same (D_ne m r) hi).1
  have he := regular_iff (D_ne m r) hf hu
  have hz : (taylor r (outer m)).coeff 4 = 0 ↔
      regular (D m r) (R0 m v r) (D m r).natDegree = 0 := by
    rw [full_coefficient m v r a ht ha,R0,residual_zero_iff (D_ne m r) hi (degree_bound hit)]
    norm_num [mul_eq_zero,hu,hn]
  refine ⟨hz,?_⟩
  rw [hz]
  obtain ⟨hlo,heq⟩ := fourth_order m v r a ht ha
  rw [← he] at heq
  rw [show 4 < (outer m).rootMultiplicity r ↔ ¬ (outer m).rootMultiplicity r = 4 by omega,
    heq,not_ne_iff]

#check full_limit
#check full_coefficient
#check vanishing
#print axioms degree_bound
#print axioms separated_product
#print axioms full_limit
#print axioms full_coefficient
#print axioms vanishing

end CubicAppell.Leading
