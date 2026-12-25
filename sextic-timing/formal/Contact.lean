import Parity
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Sextic

def spatialPoly (q : Source) (t : ℂ) := F t q.1 q.2.1 q.2.2.1 q.2.2.2

def eqs (u : Source × Pair) : Pair :=
  let g := spatialPoly u.1 u.2.2
  (g.eval u.2.1, (derivative g).eval u.2.1)

theorem refl_contact {q : Source} {x t : ℂ} (h : eqs (q,(x,t)) = 0) :
    eqs (mirror q,(-x,t)) = 0 := by
  apply Prod.ext
  · exact (reflect_value t x q).trans (congrArg Prod.fst h)
  have hh := congrArg Prod.snd h
  simp [eqs,spatialPoly,mirror,F,derivative_mul,derivative_pow] at hh ⊢
  linear_combination -hh

theorem at_time (q : Source) (t : ℂ) :
    (heat (F 0 q.1 q.2.1 q.2.2.1 q.2.2.2)).map (evalRingHom t) = spatialPoly q t := by
  rw [heat_F]
  simp [spatialPoly,F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X]

theorem common_discr (g : ℂ[X][X]) (t x : ℂ)
    (hm : g.Monic) (hd : g.natDegree = 6)
    (hm' : (g.map (evalRingHom t)).Monic) (hd' : (g.map (evalRingHom t)).natDegree = 6)
    (h₁ : (g.map (evalRingHom t)).eval x = 0)
    (h₂ : (derivative (g.map (evalRingHom t))).eval x = 0) :
    g.discr.eval t = 0 := by
  let f := g.map (evalRingHom t)
  have e := resultant_deriv (f := g) (by rw [← natDegree_pos_iff_degree_pos,hd]; decide)
  have z := resultant_eq_prod_eval f (derivative f) (f.natDegree-1)
    (natDegree_derivative_le f) (IsAlgClosed.splits f)
  have hzero : (f.roots.map (fun a => (derivative f).eval a)).prod = 0 := by
    apply Multiset.prod_eq_zero_iff.mpr
    exact Multiset.mem_map.mpr ⟨x,(mem_roots hm'.ne_zero).mpr h₁,h₂⟩
  rw [hzero,mul_zero,show f.natDegree = g.natDegree by exact hd'.trans hd.symm] at z
  unfold f at z
  rw [derivative_map,resultant_map_map,e,hd,hm.leadingCoeff] at z
  change evalRingHom t g.discr = 0
  norm_num at z
  exact z

theorem contact_time {q : Source} {x t : ℂ} (h : eqs (q,(x,t)) = 0) :
    t ∈ (sample q).roots := by
  apply (mem_roots (sample_shape q).1.ne_zero).mpr
  rw [IsRoot.def,sample,record,eval_mul]
  apply mul_eq_zero_of_right
  apply common_discr _ _ x
  · rw [heat_F]; exact (shape _ _ _ _ _).1
  · rw [heat_F]; exact (shape _ _ _ _ _).2
  · rw [at_time]; exact (shape _ _ _ _ _).1
  · rw [at_time]; exact (shape _ _ _ _ _).2
  · rw [at_time]; exact congrArg Prod.fst h
  · rw [at_time]; exact congrArg Prod.snd h

end Timing
