import Rigidity

noncomputable section
namespace WildTrace
open Polynomial

/-- A power basis in which the generator satisfies the wild trinomial.
This interface works both in the integral order and at finite precision. -/
structure Model (p e : ℕ) {R : Type*} [CommRing R] (a : R)
    (A : Type*) [CommRing A] [Algebra R A] where
  x : A
  b : Module.Basis (Fin e) R A
  basis_pow : ∀ i, b i = x ^ (i : ℕ)
  eqn : x ^ e = (-(e : R) * a) • x ^ (e-1) - (p : A)

variable {p e : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a : R}

namespace Model
variable (M : Model p e a A)

lemma repr_pow {k : ℕ} (hk : k < e) (i : Fin e) :
    M.b.repr (M.x ^ k) i = if k = i.val then 1 else 0 := by
  rw [show M.x ^ k = M.b ⟨k,hk⟩ from (M.basis_pow ⟨k,hk⟩).symm,
    M.b.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff]

/-- In reducing powers past the last basis vector, the term coming from
the constant coefficient always has index below the diagonal of interest. -/
lemma high (i : Fin e) (k : ℕ) (hk : k ≤ i.val) :
    M.b.repr (M.x ^ (e-1+k)) i =
    (-(e : R)*a)^k * M.b.repr (M.x ^ (e-1)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : M.x ^ (e-1+(k+1)) =
        (-(e : R)*a) • M.x ^ (e-1+k) - (p : R) • M.x ^ k := by
      have hi := i.isLt
      rw [show e-1+(k+1) = e+k by omega, pow_add, M.eqn, sub_mul,
        smul_mul_assoc, ← pow_add, Algebra.smul_def (p : R), map_natCast]
    rw [step, map_sub, map_smul, map_smul, Finsupp.sub_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        ih (by omega), M.repr_pow (by omega : k < e) i, ite_eq_right (by omega)]
    ring

include M in
theorem trace_one : Algebra.trace R A 1 = (e : R) := by
  simpa [nsmul_eq_mul] using Algebra.trace_algebraMap_of_basis M.b (1 : R)

theorem trace_pow {k : ℕ} (hk : 0 < k) (he : k < e) :
    Algebra.trace R A (M.x ^ k) = (-(e : R)*a)^k := by
  let top : Fin e := ⟨e-1, by omega⟩
  rw [Algebra.trace_eq_matrix_trace M.b, Matrix.trace, Finset.sum_eq_single top]
  · change Algebra.leftMulMatrix M.b (M.x ^ k) top top = _
    rw [Algebra.leftMulMatrix_eq_repr_mul, M.basis_pow, mul_comm, ← pow_add]
    change M.b.repr (M.x ^ (e-1+k)) top = _
    rw [M.high top k (by dsimp [top]; omega), M.repr_pow (by omega), ite_eq_left rfl, mul_one]
  · intro i _ hi
    change Algebra.leftMulMatrix M.b (M.x ^ k) i i = _
    rw [Algebra.leftMulMatrix_eq_repr_mul, M.basis_pow, ← pow_add]
    have ne : e-1 ≠ i.val := fun h => hi (Fin.ext h.symm)
    by_cases small : k+i.val < e
    · rw [M.repr_pow small, ite_eq_right (by omega)]
    · let l := k+i.val-(e-1)
      rw [show k+i.val = e-1+l by dsimp [l]; omega, M.high i l (by dsimp [l]; omega),
        M.repr_pow (by omega), ite_eq_right ne, mul_zero]
  · simp

include M in
/-- Applies to the whole module, not only the cubic diagonal. -/
theorem trace_vanish (h : (e : R) = 0) : Algebra.trace R A = 0 := by
  apply M.b.ext
  intro i
  rw [M.basis_pow, LinearMap.zero_apply]
  by_cases hz : i.val = 0
  · rw [hz, pow_zero, M.trace_one, h]
  · rw [M.trace_pow (Nat.pos_of_ne_zero hz) i.isLt, h, neg_zero, zero_mul, zero_pow hz]

end Model

def trinomial (p e : ℕ) (a : R) : R[X] :=
  X^e + (C ((e : R)*a) * X^(e-1) + C (p : R))

abbrev Order (p e : ℕ) (a : R) := AdjoinRoot (trinomial p e a)

lemma eval_trinomial (p e : ℕ) (a : R) (x : A) :
    aeval x (trinomial p e a) = x^e + ((e : A)*algebraMap R A a*x^(e-1)+(p:A)) := by
  rw [trinomial, map_add, map_pow, aeval_X, map_add, map_mul, aeval_C, map_mul,
    map_pow, aeval_X, aeval_C, map_natCast, map_natCast]

section
variable [Nontrivial R]

lemma lower_degree (p : ℕ) (a : R) (he : 0 < e) :
    (C ((e : R)*a) * X^(e-1) + C (p : R)).degree < (e : WithBot ℕ) := by
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (degree_mul_le _ _)
    rw [degree_X_pow]
    exact lt_of_le_of_lt (add_le_add_left degree_C_le _)
      (by simp; omega)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast he)

def standard (p : ℕ) (a : R) (he : 0 < e) : Model p e a (Order p e a) := by
  let pb := AdjoinRoot.powerBasis' (g := trinomial p e a)
    (monic_X_pow_add (lower_degree p a he))
  have hd : pb.dim = e := by
    rw [show pb.dim = (trinomial p e a).natDegree from AdjoinRoot.powerBasis'_dim _]
    unfold trinomial
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact lower_degree p a he
  refine ⟨AdjoinRoot.root _, pb.basis.reindex (finCongr hd), ?_, ?_⟩
  · intro i
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  · let y := AdjoinRoot.root (trinomial p e a)
    have hr : aeval y (trinomial p e a) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change y ^ e = _ • y ^ (e-1) - _
    rw [eval_trinomial] at hr
    rw [Algebra.smul_def, map_mul, map_neg, map_natCast]
    linear_combination hr
end
end WildTrace
