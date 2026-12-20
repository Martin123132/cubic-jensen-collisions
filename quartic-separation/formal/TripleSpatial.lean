import TripleLift
import TripleOrder

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

variable {m : ℕ} {v r a : ℂ}

theorem hit_iff : Hit m v r a ↔ (F m v r).rootMultiplicity a = 3 := by
  have hn := (F_shape m v r).1.ne_zero
  constructor
  · intro hit
    obtain ⟨b,_,_,hb,_,_,he,_,_⟩ := factor3 _ a hit.value hit.first hit.second
    have he' : ¬b.IsRoot a := by
      change b.eval a ≠ 0
      rw [he]
      exact div_ne_zero hit.nonzero (by norm_num)
    let l := X-C a
    have hf : F m v r = l*(l*(l*b)) := by rw [hb]; unfold l; ring
    have nz : l*(l*(l*b)) ≠ 0 := by rwa [← hf]
    have nz' := right_ne_zero_of_mul nz
    have nz'' := right_ne_zero_of_mul nz'
    rw [hf,rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
      rootMultiplicity_eq_zero he']
    simp [l,rootMultiplicity_X_sub_C]
  · intro h
    obtain ⟨g,he,hg⟩ := (F m v r).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn a
    rw [h,pow_succ,pow_succ,pow_one] at he
    have hne : g.eval a ≠ 0 := fun e => hg (dvd_iff_isRoot.mpr e)
    constructor
    · simp [he]
    · simp [he,derivative_mul]
    · simp [he,derivative_mul]
    · have hh : third (F m v r) a = 6*g.eval a := by
        simp only [he,third,derivative_mul,map_add,map_sub,derivative_X,derivative_C,
          derivative_one,derivative_zero,eval_mul,eval_sub,eval_add,eval_X,eval_C,eval_one,eval_zero]
        ring
      rw [hh]
      exact mul_ne_zero (by norm_num) hne

theorem Hit.degree (hit : Hit m v r a) : 2 ≤ m := by
  have hn := hit.nonzero
  have ht : 3 ≤ m := by
    by_contra! h
    have e : (derivative^[3]) (F m v r) = 0 :=
      iterate_derivative_eq_zero (by rw [(F_shape _ _ _).2]; omega)
    change (F m v r).derivative.derivative.derivative = 0 at e
    exact hn (by simp [third,e])
  omega

theorem spatial_cluster (hit : Hit m v r a) :
    ∃ u s w, Cluster (fun t => F m (v+t^2) r) a 1 u s w := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-6:ℂ) (show 0 < 2 by decide)
  have hn : b ≠ 0 := by intro e; rw [e] at hb; norm_num at hb
  obtain ⟨u,hu,eu,ru⟩ := spatial_lift hit 0 (by norm_num)
  obtain ⟨s,hs,es,rs⟩ := spatial_lift hit b (by linear_combination b*hb)
  obtain ⟨w,hw,ew,rw'⟩ := spatial_lift hit (-b) (by linear_combination -b*hb)
  refine ⟨u,s,w,by decide,hu.continuousAt,hs.continuousAt,hw.continuousAt,?_,?_⟩
  · rw [eu,es,ew]
    exact ⟨Ne.symm hn,Ne.symm (neg_ne_zero.mpr hn),fun h => hn (by linear_combination h/2)⟩
  · simpa only [loc,pow_one] using ru.and (rs.and rw')

/-- At an exactly triple location the heat order is at least three.
    Equality is equivalent to the absence of other spatial contacts at the same heat. -/
theorem inner_order (hit : Hit m v r a) :
    3 ≤ (D m r).rootMultiplicity v ∧
    ((D m r).rootMultiplicity v = 3 ↔ Alone (F m v r) a) := by
  obtain ⟨u,s,w,c⟩ := spatial_cluster hit
  have he := shifted (D m r) (D_ne _ _) v 2 (by decide)
  simp only [D_eval] at he
  have h := c.account (vary_x m v r) (fun _ => (F_shape _ _ _).1.ne_zero)
    (by simpa using (hit_iff.mp hit)) (fun t => by simp only [(F_shape _ _ _).1.leadingCoeff,
      (F_shape _ _ _).2,and_self]) he
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [← h.2]
  omega

#print axioms hit_iff
#print axioms spatial_cluster
#print axioms inner_order

end CubicAppell.Triple
