import TripleRing

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

def loc (a : ℂ) (k : ℕ) (u : ℂ → ℂ) (t : ℂ) := a + t^k * u t

def Apart (x y z : ℂ) := x ≠ y ∧ x ≠ z ∧ y ≠ z

structure Cluster (p : ℂ → ℂ[X]) (a : ℂ) (k : ℕ) (u v w : ℂ → ℂ) : Prop where
  pos : 0 < k
  cu : ContinuousAt u 0
  cv : ContinuousAt v 0
  cw : ContinuousAt w 0
  distinct : Apart (u 0) (v 0) (w 0)
  roots : ∀ᶠ t in 𝓝 0, (p t).eval (loc a k u t) = 0 ∧
    (p t).eval (loc a k v t) = 0 ∧ (p t).eval (loc a k w t) = 0

def rem3 (p : ℂ[X]) (x y z : ℂ) := ((p /ₘ (X-C x)) /ₘ (X-C y)) /ₘ (X-C z)

def factor (p g : ℂ[X]) (x y z : ℂ) := p = (X-C x)*((X-C y)*((X-C z)*g))

theorem peel_three {x y z : ℂ} {p : ℂ[X]} (h : Apart x y z)
    (hx : p.eval x = 0) (hy : p.eval y = 0) (hz : p.eval z = 0) :
    factor p (rem3 p x y z) x y z := by
  let b := p /ₘ (X-C x)
  let c := b /ₘ (X-C y)
  have he : p = (X-C x)*b := (mul_divByMonic_eq_iff_isRoot.mpr hx).symm
  have hy' : b.eval y = 0 := by
    simpa [he,sub_ne_zero.mpr (Ne.symm h.1)] using hy
  have he' : b = (X-C y)*c := (mul_divByMonic_eq_iff_isRoot.mpr hy').symm
  have hz' : c.eval z = 0 := by
    simpa [he,he',sub_ne_zero.mpr (Ne.symm h.2.1),sub_ne_zero.mpr (Ne.symm h.2.2)] using hz
  exact he.trans (congrArg (fun g => (X-C x)*g) (he'.trans
    (congrArg (fun g => (X-C y)*g) (mul_divByMonic_eq_iff_isRoot.mpr hz').symm)))

theorem peel_same {a : ℂ} {p : ℂ[X]} (hn : p ≠ 0) (h : p.rootMultiplicity a = 3) :
    factor p (rem3 p a a a) a a a ∧ (rem3 p a a a).eval a ≠ 0 := by
  obtain ⟨g,he,hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn a
  rw [h,pow_succ,pow_succ,pow_one] at he
  rw [mul_assoc,mul_assoc] at he
  have hr : rem3 p a a a = g := by
    rw [he,rem3,mul_divByMonic_cancel_left _ (monic_X_sub_C a),
      mul_divByMonic_cancel_left _ (monic_X_sub_C a),mul_divByMonic_cancel_left _ (monic_X_sub_C a)]
  rw [hr]
  exact ⟨he,fun e => hg (dvd_iff_isRoot.mpr e)⟩

variable {p : ℂ → ℂ[X]} {a : ℂ} {k : ℕ} {u v w : ℂ → ℂ}

theorem loc_cont (a : ℂ) (k : ℕ) (h : ContinuousAt u 0) :
    ContinuousAt (loc a k u) 0 := by unfold loc; fun_prop

theorem loc_zero (a : ℂ) (hk : 0 < k) (u : ℂ → ℂ) :
    loc a k u 0 = a := by simp [loc,zero_pow hk.ne']

def tail3 (p : ℂ → ℂ[X]) (a : ℂ) (k : ℕ) (u v w : ℂ → ℂ) (t : ℂ) :=
  rem3 (p t) (loc a k u t) (loc a k v t) (loc a k w t)

theorem Cluster.varies (c : Cluster p a k u v w) (h : Varies p) :
    Varies (tail3 p a k u v w) :=
  ((h.peel_root _ (loc_cont _ _ c.cu)).peel_root _ (loc_cont _ _ c.cv)).peel_root _
    (loc_cont _ _ c.cw)

theorem Cluster.apart (c : Cluster p a k u v w) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), Apart (loc a k u t) (loc a k v t) (loc a k w t) := by
  have aux (x y : ℂ → ℂ) (hx : ContinuousAt x 0) (hy : ContinuousAt y 0) (he : x 0 ≠ y 0) :
      ∀ᶠ t in 𝓝[≠] (0:ℂ), loc a k x t ≠ loc a k y t := by
    filter_upwards [self_mem_nhdsWithin,((hx.sub hy).eventually_ne (sub_ne_zero.mpr he)).filter_mono
      nhdsWithin_le_nhds] with t ht hne
    exact fun h => hne (sub_eq_zero.mpr
      (mul_left_cancel₀ (pow_ne_zero k (show t ≠ 0 from ht)) (add_left_cancel h)))
  exact (aux u v c.cu c.cv c.distinct.1).and ((aux u w c.cu c.cw c.distinct.2.1).and
    (aux v w c.cv c.cw c.distinct.2.2))

theorem Cluster.division (c : Cluster p a k u v w) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), factor (p t) (tail3 p a k u v w t)
      (loc a k u t) (loc a k v t) (loc a k w t) := by
  filter_upwards [c.apart,c.roots.filter_mono nhdsWithin_le_nhds] with t he ht
  exact peel_three he ht.1 ht.2.1 ht.2.2

theorem Cluster.tail_unit (c : Cluster p a k u v w) (hn : p 0 ≠ 0)
    (h : (p 0).rootMultiplicity a = 3) : (tail3 p a k u v w 0).eval a ≠ 0 := by
  simp only [tail3,loc_zero a c.pos]
  exact (peel_same hn h).2

theorem Cluster.disk (c : Cluster p a k u v w) (hp : Varies p) (hn : p 0 ≠ 0)
    (h : (p 0).rootMultiplicity a = 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      dist (loc a k u t) a < ε ∧ dist (loc a k v t) a < ε ∧ dist (loc a k w t) a < ε ∧
      Apart (loc a k u t) (loc a k v t) (loc a k w t) ∧
      ∀ z, dist z a < ε → ((p t).eval z = 0 ↔
        z = loc a k u t ∨ z = loc a k v t ∨ z = loc a k w t) := by
  have ht := (c.varies hp).cont (a := a)
  obtain ⟨U,hU,V,hV,he⟩ := mem_nhds_prod_iff.mp (ht.eventually_ne (c.tail_unit hn h))
  obtain ⟨ε,hpos,he'⟩ := Metric.mem_nhds_iff.mp hV
  have clos (x : ℂ → ℂ) (hx : ContinuousAt x 0) :
      ∀ᶠ t in 𝓝[≠] (0:ℂ), dist (loc a k x t) a < ε := by
    have hh := (loc_cont a k hx).tendsto
    rw [loc_zero a c.pos] at hh
    exact (hh.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds _ hpos)
  refine ⟨ε,hpos,?_⟩
  filter_upwards [clos u c.cu,clos v c.cv,clos w c.cw,c.apart,c.division,
    mem_nhdsWithin_of_mem_nhds hU] with t h1 h2 h3 ha hf hu
  refine ⟨h1,h2,h3,ha,fun z hz => ?_⟩
  have nz : (tail3 p a k u v w t).eval z ≠ 0 := he (show (t,z) ∈ U ×ˢ V from ⟨hu,he' hz⟩)
  unfold factor at hf
  simp [hf,nz,sub_eq_zero]

#print axioms Cluster.disk

end CubicAppell.Triple
