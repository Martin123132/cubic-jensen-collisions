import QuarticJet

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

/-- The spatial third derivative and the weighted Euler expression. -/
def third (p : ℂ[X]) (a : ℂ) := p.derivative.derivative.derivative.eval a

def force (m : ℕ) (v a : ℂ) (p : ℂ[X]) : ℂ :=
  4*(m:ℂ)*p.eval a - 4*a*p.derivative.eval a -
    8*v*p.derivative.derivative.eval a - third p a

theorem force_P (n m : ℕ) (v a : ℂ) :
    force m v a (P v n) = 4*((m:ℂ)-n)*(P v n).eval a := by
  simp only [force,third,ode,eval_sub,eval_mul,eval_X,eval_C]
  ring

def push (m : ℕ) (v a r : ℂ) := ∑ j ∈ Finset.range (m/4),
  wt m j * ((j:ℂ)+1) * r^j * (P v (m-4*(j+1))).eval a

theorem radial (m : ℕ) (v a r : ℂ) :
    HasDerivAt (fun s => (F m v s).eval a) (push m v a r) r := by
  simp only [F,U,at_quarter,eval_add,eval_finsetSum,eval_mul,eval_C,RingHom.id_apply,push]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_assoc] using
    ((hasDerivAt_pow (j+1) r).const_mul (wt m j)).mul_const ((P v (m-4*(j+1))).eval a)

theorem euler (m : ℕ) (v a r : ℂ) :
    force m v a (F m v r) = 16*r * push m v a r := by
  have hadd (p g : ℂ[X]) : force m v a (p+g) = force m v a p + force m v a g := by
    simp only [force,third,map_add,eval_add]
    ring
  have hmul (w : ℂ) (p : ℂ[X]) : force m v a (C w * p) = w * force m v a p := by
    simp only [force,third,derivative_C_mul,eval_mul,eval_C]
    ring
  have hsum (t : Finset ℕ) (p : ℕ → ℂ[X]) :
      force m v a (∑ i ∈ t, p i) = ∑ i ∈ t, force m v a (p i) := by
    induction t using Finset.induction_on with
    | empty => simp [force,third]
    | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,hadd,ih]
  simp only [F,U,RingHom.id_apply,at_quarter,hadd,hsum,hmul,force_P,sub_self,
    mul_zero,zero_mul,zero_add,push,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Nat.cast_sub (show 4*(j+1) ≤ m by omega)]
  push_cast
  ring

theorem thermal (m : ℕ) (v a r : ℂ) :
    HasDerivAt (fun s => (F m s r).eval a) ((F m v r).derivative.derivative.eval a) v := by
  have h (n : ℕ) : HasDerivAt (fun s => (P s n).eval a)
      ((P v n).derivative.derivative.eval a) v := by
    simpa only [at_zero] using heat_partial n a v
  simp only [F,U,at_quarter,map_add,derivative_sum,derivative_C_mul,eval_add,
    eval_finsetSum,eval_mul,eval_C]
  exact (h m).add (HasDerivAt.fun_sum fun j _ => (h _).const_mul _)

/-- Exactly triple, without any condition on the remaining roots. -/
structure Hit (m : ℕ) (v r a : ℂ) : Prop where
  value : (F m v r).eval a = 0
  first : (F m v r).derivative.eval a = 0
  second : (F m v r).derivative.derivative.eval a = 0
  nonzero : third (F m v r) a ≠ 0

variable {m : ℕ} {v r a : ℂ}

theorem Hit.identity (h : Hit m v r a) :
    16*r * push m v a r = -third (F m v r) a := by
  simp [← euler,force,h.value,h.first,h.second]

theorem Hit.regular (h : Hit m v r a) : r ≠ 0 ∧ push m v a r ≠ 0 := by
  have hn : 16*r * push m v a r ≠ 0 := by rw [h.identity]; exact neg_ne_zero.mpr h.nonzero
  exact ⟨fun e => hn (by rw [e]; ring),fun e => hn (by rw [e,mul_zero])⟩

#print axioms euler
#print axioms radial
#print axioms thermal
#print axioms Hit.regular

end CubicAppell.Triple
