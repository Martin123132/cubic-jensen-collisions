import Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace WildTrace
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "E" => (p^t)

lemma integral_equation (a b : ℤ_[p]ˣ) (y : whole t b) (ht : 0 < t) :
    evalAt p E (algebraMap Z (whole t b) (a:Z)) y = 0 ↔
      Polynomial.aeval (embed t b y) (trinomial p E (algebraMap Z K (a:Z))) = 0 := by
  have inj := (field_bridge b ht (Nat.succ_pos 0)).2.1
  rw [← inj.eq_iff, eval_trinomial, ← add_assoc, ← IsScalarTower.algebraMap_apply]
  simp only [evalAt,map_add,map_mul,map_pow,map_natCast,AlgHom.commutes,map_zero]

lemma labels_of_fields (hp : 3 < p) (ht : 0 < t) (a b : ℤ_[p]ˣ)
    (F : extension t a ≃ₐ[K] extension t b) : label a = label b := by
  let x := AdjoinRoot.root (trinomial p E (algebraMap Z K (a:Z)))
  have hx : IsIntegral Z x :=
    (integral_image a ht x).mpr ⟨AdjoinRoot.root _,
      AdjoinRoot.map_root (algebraMap Z K) _ _ (dvd_of_eq (trinomial_map _).symm)⟩
  obtain ⟨y,hy⟩ := (integral_image b ht (F x)).mp (hx.map F)
  apply (integral_root_iff hp ht a b).mp
  refine ⟨y,(integral_equation a b y ht).mpr ?_⟩
  rw [hy, Polynomial.aeval_algHom_apply]
  have hx₀ : Polynomial.aeval x (trinomial p E (algebraMap Z K (a:Z))) = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  rw [hx₀,map_zero]

lemma fields_of_labels (hp : 3 < p) (ht : 0 < t) {a b : ℤ_[p]ˣ} (h : label a = label b) :
    Nonempty (extension t a ≃ₐ[K] extension t b) := by
  obtain ⟨y,hy⟩ := approximate hp ht h
  have hz := (integral_equation a b y ht).mp hy
  let F : extension t a →ₐ[K] extension t b :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId K _) (embed t b y) hz
  have he := pow_pos (Fact.out : p.Prime).pos t
  have := Module.Finite.of_basis (standard p (algebraMap Z K (a:Z)) he).b
  have := Module.Finite.of_basis (standard p (algebraMap Z K (b:Z)) he).b
  have dim : Module.finrank K (extension t a) = Module.finrank K (extension t b) := by
    rw [Module.finrank_eq_card_basis (standard p (algebraMap Z K (a:Z)) he).b,
      Module.finrank_eq_card_basis (standard p (algebraMap Z K (b:Z)) he).b]
  have : Fact (Irreducible (trinomial p E (algebraMap Z K (a:Z)))) := ⟨irreducible _ ht⟩
  have : Fact (Irreducible (trinomial p E (algebraMap Z K (b:Z)))) := ⟨irreducible _ ht⟩
  have hi := F.toRingHom.injective
  exact ⟨AlgEquiv.ofBijective F ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) dim).mp hi⟩⟩

theorem fields_iff (hp : 3 < p) (ht : 0 < t) (a b : ℤ_[p]ˣ) :
    Nonempty (extension t a ≃ₐ[K] extension t b) ↔ label a = label b :=
  ⟨fun ⟨F⟩ => labels_of_fields hp ht a b F,fields_of_labels hp ht⟩

theorem detects_fields (hp : 3 < p) (ht : 0 < t) (hs : 2*t+2 ≤ s) (a b : ℤ_[p]ˣ) :
    same t s a b ↔ Nonempty (extension t a ≃ₐ[K] extension t b) := by
  rw [field_law hp ht (by omega), fields_iff hp ht]
  simp [criterion,show ¬s ≤ t+1 by omega,show ¬s ≤ 2*t+1 by omega,Units.ext_iff]

end WildTrace
