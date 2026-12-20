import TripleCluster

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem line {p g f : ℂ[X]} {x : ℂ} (h : p = (X-C x)*g) (hp : p ≠ 0) :
    resultant p f p.natDegree f.natDegree = f.eval x * resultant g f g.natDegree f.natDegree := by
  have hg : g ≠ 0 := right_ne_zero_of_mul (h ▸ hp : (X-C x)*g ≠ 0)
  rw [h,natDegree_mul (monic_X_sub_C x).ne_zero hg,resultant_mul_left _ _ _ _ le_rfl,
    natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl]

theorem result_three {p g : ℂ[X]} {x y z : ℂ} (h : factor p g x y z) (hp : p ≠ 0) :
    p.natDegree = 3 + g.natDegree ∧
    resultant p p.derivative p.natDegree p.derivative.natDegree =
      (p.derivative.eval x * p.derivative.eval y * p.derivative.eval z) *
      resultant g p.derivative g.natDegree p.derivative.natDegree := by
  unfold factor at h
  have hn := right_ne_zero_of_mul (show (X-C x)*((X-C y)*((X-C z)*g)) ≠ 0 by rwa [← h])
  have hn' := right_ne_zero_of_mul hn
  have hg := right_ne_zero_of_mul hn'
  constructor
  · rw [h,natDegree_mul (monic_X_sub_C x).ne_zero hn,natDegree_mul (monic_X_sub_C y).ne_zero hn',
      natDegree_mul (monic_X_sub_C z).ne_zero hg]
    simp only [natDegree_X_sub_C]
    omega
  · rw [line h hp,line rfl hn,line rfl hn']
    ring

theorem val_three {p g : ℂ[X]} {x y z : ℂ} (h : factor p g x y z) :
    p.derivative.eval x * p.derivative.eval y * p.derivative.eval z =
      -((x-y)^2 * (x-z)^2 * (y-z)^2) * (g.eval x * g.eval y * g.eval z) := by
  unfold factor at h
  simp only [h,derivative_mul,map_sub,derivative_C,derivative_X,eval_sub,eval_add,eval_mul,
    eval_X,eval_C,eval_one,eval_zero]
  ring

def Alone (p : ℂ[X]) (a : ℂ) := ∀ z : ℂ, p.eval z = 0 → p.derivative.eval z = 0 → z = a

def regular (p : ℂ[X]) (g : ℂ[X]) (n : ℕ) :=
  resultant g p.derivative (n-3) (n-1)

theorem regular_iff {p g : ℂ[X]} {a : ℂ} (hp : p ≠ 0)
    (h : factor p g a a a) (hu : g.eval a ≠ 0) :
    regular p g p.natDegree ≠ 0 ↔ Alone p a := by
  have hd := (result_three h hp).1
  have hg : g ≠ 0 := fun he => hu (by simp [he])
  rw [regular,show p.natDegree-3 = g.natDegree by omega,← natDegree_derivative,
    Ne,resultant_eq_zero_iff,Event.coprime_iff]
  have hf (z : ℂ) : p.eval z = 0 ↔ z = a ∨ g.eval z = 0 := by
    unfold factor at h
    simp [h,sub_eq_zero]
  constructor
  · intro he z hz hd'
    rcases (hf z).mp hz with heq | heq
    · exact heq
    exact False.elim (he ⟨Or.inl hg,fun hs => (hs z).elim (fun e => e heq) (fun e => e hd')⟩)
  · intro ho he
    apply he.2
    intro z
    by_cases he' : g.eval z = 0
    · exact Or.inr fun e => hu (ho z ((hf z).mpr (Or.inr he')) e ▸ he')
    exact Or.inl he'

variable {p : ℂ → ℂ[X]} {a : ℂ} {k : ℕ} {u v w : ℂ → ℂ}

/-- The three evaluation factors in the resultant, without the residual roots. -/
def localPart (p : ℂ → ℂ[X]) (a : ℂ) (k : ℕ) (u v w : ℂ → ℂ) (t : ℂ) :=
  (p t).derivative.eval (loc a k u t) * (p t).derivative.eval (loc a k v t) *
    (p t).derivative.eval (loc a k w t)

theorem Cluster.contribution (c : Cluster p a k u v w) (hp : Varies p) (hn : p 0 ≠ 0)
    (h : (p 0).rootMultiplicity a = 3) : Exact (localPart p a k u v w) (6*k) := by
  let g := tail3 p a k u v w
  let L (t : ℂ) := -((u t-v t)^2*(u t-w t)^2*(v t-w t)^2)
  let J (x : ℂ → ℂ) (t : ℂ) := (g t).eval (loc a k x t)
  have cj (x : ℂ → ℂ) (hx : ContinuousAt x 0) : ContinuousAt (J x) 0 := by
    have e := (c.varies hp).cont (a := loc a k x 0)
    exact e.comp (f := fun t => (t,loc a k x t)) (continuousAt_id.prodMk_nhds (loc_cont a k hx))
  have nj (x : ℂ → ℂ) : J x 0 ≠ 0 := by
    simp only [J,loc_zero a c.pos]
    exact c.tail_unit hn h
  have hl : ContinuousAt L 0 := (((c.cu.sub c.cv).pow 2).mul
    ((c.cu.sub c.cw).pow 2) |>.mul ((c.cv.sub c.cw).pow 2)).neg
  have nl : L 0 ≠ 0 := by
    simp [L,sub_ne_zero.mpr c.distinct.1,sub_ne_zero.mpr c.distinct.2.1,
      sub_ne_zero.mpr c.distinct.2.2]
  refine ⟨L 0*(J u 0*J v 0*J w 0),mul_ne_zero nl (mul_ne_zero (mul_ne_zero (nj u) (nj v)) (nj w)),?_⟩
  apply ((hl.mul (((cj u c.cu).mul (cj v c.cv)).mul (cj w c.cw))).tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [c.division,self_mem_nhdsWithin] with t he ht
  change L t*(J u t*J v t*J w t) = localPart p a k u v w t / t^(6*k)
  rw [localPart,val_three he,eq_div_iff (pow_ne_zero _ (show t ≠ 0 from ht))]
  simp only [L,J,g,loc,mul_comm 6 k,pow_mul]
  ring

#print axioms Cluster.contribution

end CubicAppell.Triple
