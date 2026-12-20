import TripleResult

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem shifted (p : ℂ[X]) (hp : p ≠ 0) (v : ℂ) (s : ℕ) (hs : 0 < s) :
    Exact (fun t => p.eval (v+t^s)) (s*p.rootMultiplicity v) := by
  obtain ⟨g,he,hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp v
  have hn : g.eval v ≠ 0 := fun hz => hg (dvd_iff_isRoot.mpr hz)
  refine ⟨g.eval v,hn,?_⟩
  have ht : Tendsto (fun t : ℂ => v+t^s) (𝓝[≠] 0) (𝓝 v) := by
    simpa [zero_pow hs.ne'] using (tendsto_const_nhds (x := v)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).pow s)
  apply ((g.hasDerivAt v).continuousAt.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change g.eval (v+t^s) = p.eval (v+t^s) / _
  conv_rhs => lhs; rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left]
  rw [← pow_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (show t ≠ 0 from ht'))]

theorem compare {f l b : ℂ → ℂ} {n k : ℕ} (hf : Exact f n) (hl : Exact l k)
    (hb : ContinuousAt b 0) (he : f =ᶠ[𝓝[≠] 0] fun t => l t * b t) :
    k ≤ n ∧ (n = k ↔ b 0 ≠ 0) := by
  have hh : b 0 ≠ 0 → n = k := by
    intro hn
    have e := hf.congr he
    simpa using e.unique (hl.mul (Exact.of_zero hb hn))
  obtain ⟨u,hu,tu⟩ := hf
  obtain ⟨v,hv,tv⟩ := hl
  have ht : Tendsto (fun t => f t / t^k) (𝓝[≠] 0) (𝓝 (v*b 0)) := by
    apply (tv.mul (hb.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [he] with t h
    change f t = l t * b t at h
    rw [h,div_mul_eq_mul_div]
  constructor
  · by_contra! h
    have h0 : Tendsto (fun z : ℂ => z^(k-n)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_pow (show k-n ≠ 0 by omega)] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).pow (k-n))
    have tz : Tendsto (fun t => f t / t^n) (𝓝[≠] 0) (𝓝 (v*b 0*0)) := by
      apply (ht.mul h0).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z ≠ 0 := hz
      change f z / z^k * z^(k-n) = _
      rw [pow_sub₀ _ hn h.le]
      field_simp
    rw [mul_zero] at tz
    exact hu (tendsto_nhds_unique tu tz)
  · refine ⟨fun h hn => ?_,hh⟩
    rw [h] at tu
    rw [hn,mul_zero] at ht
    exact hu (tendsto_nhds_unique tu ht)

variable {p : ℂ → ℂ[X]} {a : ℂ} {k : ℕ} {u v w : ℂ → ℂ}

theorem Cluster.account (c : Cluster p a k u v w) (hp : Varies p) (hn : ∀ t, p t ≠ 0)
    (h : (p 0).rootMultiplicity a = 3)
    (fixed : ∀ t, (p t).natDegree = (p 0).natDegree ∧ (p t).leadingCoeff = (p 0).leadingCoeff)
    {n : ℕ} (he : Exact (fun t => (p t).discr) n) :
    6*k ≤ n ∧ (n = 6*k ↔ Alone (p 0) a) := by
  let g := tail3 p a k u v w
  let d := (p 0).natDegree
  let L := (-1:ℂ)^(d*(d-1)/2) * (p 0).leadingCoeff
  have hnL : L ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoeff_ne_zero.mpr (hn 0))
  let b (t : ℂ) := regular (p t) (g t) d / L
  have hb : ContinuousAt b 0 := (hp.res (c.varies hp) (d-3) (d-1)).div_const L
  have hb0 : b 0 ≠ 0 ↔ Alone (p 0) a := by
    have hg : factor (p 0) (g 0) a a a := by
      simp only [g,tail3,loc_zero a c.pos]
      exact (peel_same (hn 0) h).1
    unfold b
    rw [ne_eq,div_eq_zero_iff,or_iff_left hnL]
    exact regular_iff (hn 0) hg (c.tail_unit (hn 0) h)
  rw [← hb0]
  apply compare he (c.contribution hp (hn 0) h) hb
  filter_upwards [c.division] with t ht
  obtain ⟨hdeg,hres⟩ := result_three ht (hn t)
  have hpos : 0 < (p t).degree := natDegree_pos_iff_degree_pos.mp (by omega)
  rw [natDegree_derivative,resultant_deriv hpos] at hres
  change (p t).natDegree = 3 + (g t).natDegree at hdeg
  have hsub : (g t).natDegree = d-3 := by
    rw [(fixed t).1] at hdeg
    unfold d
    omega
  rw [(fixed t).1,(fixed t).2,hsub] at hres
  change L * (p t).discr = localPart p a k u v w t * regular (p t) (g t) d at hres
  change (p t).discr = localPart p a k u v w t * (regular (p t) (g t) d / L)
  rw [← mul_div_assoc,← hres,mul_div_cancel_left₀ _ hnL]

#print axioms shifted
#print axioms Cluster.account

end CubicAppell.Triple
