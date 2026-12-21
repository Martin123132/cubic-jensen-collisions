import Classes

noncomputable section
namespace WildTrace

variable {R S : Type*} [CommRing R] [CommRing S]
variable {e p : ℕ} {a : R}

theorem trinomial_map (f : R →+* S) :
    (trinomial p e a).map f = trinomial p e (f a) := by
  simp [trinomial]

def change (p e : ℕ) (a : R) (f : R →+* S) :
    Order p e a →+* Order p e (f a) :=
  AdjoinRoot.map f _ _ (dvd_of_eq (trinomial_map f).symm)

section
variable [Nontrivial R] [Nontrivial S]

lemma change_basis (he : 0 < e) (f : R →+* S) (i : Fin e) :
    change p e a f ((standard p a he).b i) = (standard p (f a) he).b i := by
  rw [Model.basis_pow, Model.basis_pow, map_pow]
  exact congrArg (· ^ i.val) (AdjoinRoot.map_root f _ _ _)

omit [Nontrivial R] [Nontrivial S] in
lemma change_smul (f : R →+* S) (z : Order p e a) (c : R) :
    change p e a f (c • z) = f c • change p e a f z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.algebraMap_eq]
  exact congrArg (· * change p e a f z) (AdjoinRoot.map_of f _ _ _ c)

lemma change_in_basis (he : 0 < e) (f : R →+* S) (z : Order p e a) :
    change p e a f z = ∑ i, f ((standard p a he).b.repr z i) •
        (standard p (f a) he).b i := by
  conv => lhs; arg 2; rw [← (standard p a he).b.sum_repr z]
  simp only [map_sum, change_smul, change_basis]

lemma change_repr (he : 0 < e) (f : R →+* S) (z : Order p e a) (i : Fin e) :
    (standard p (f a) he).b.repr (change p e a f z) i =
      f ((standard p a he).b.repr z i) := by
  rw [change_in_basis he]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem change_inj (he : 0 < e) (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (change p e a f) := by
  intro x y h
  apply (standard p a he).b.repr.injective
  ext i
  exact hf (by rw [← change_repr he f, ← change_repr he f, h])

theorem change_surj (he : 0 < e) (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (change p e a f) := by
  intro z
  let r := Function.surjInv hf
  refine ⟨∑ i, r ((standard p (f a) he).b.repr z i) • (standard p a he).b i,?_⟩
  simp only [map_sum, change_smul, change_basis, r, Function.surjInv_eq]
  exact (standard p (f a) he).b.sum_repr z

/-- Extension of scalars for the actual trace, without separability or
a field hypothesis on the target. -/
theorem change_trace (he : 0 < e) (f : R →+* S) (z : Order p e a) :
    Algebra.trace S _ (change p e a f z) = f (Algebra.trace R _ z) := by
  let M := standard p a he
  let N := standard p (f a) he
  rw [Algebra.trace_eq_matrix_trace N.b, Algebra.trace_eq_matrix_trace M.b,
    Matrix.trace, Matrix.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  change (standard p (f a) he).b.repr
    (change p e a f z * (standard p (f a) he).b i) i = _
  rw [← change_basis he f, ← map_mul, change_repr]

theorem change_kernel (he : 0 < e) (f : R →+* S)
    (q : R) (hq : ∀ c, f c = 0 ↔ q ∣ c) (z : Order p e a) :
    change p e a f z = 0 ↔ algebraMap R (Order p e a) q ∣ z := by
  constructor
  · intro h
    rw [← (standard p a he).b.sum_repr z]
    apply Finset.dvd_sum
    intro i _
    have hd := (hq ((standard p a he).b.repr z i)).mp (by
      rw [← change_repr he f,h]; simp)
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_left (map_dvd _ hd) _
  · rintro ⟨y,rfl⟩
    rw [← Algebra.smul_def, change_smul, (hq _).mpr (dvd_refl q), zero_smul]

end
end WildTrace
