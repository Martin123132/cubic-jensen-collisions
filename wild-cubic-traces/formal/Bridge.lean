import Integers

noncomputable section
namespace WildTrace
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)

abbrev whole (t : ℕ) (a : ℤ_[p]ˣ) := Order p (p^t) (a : Z)
abbrev extension (t : ℕ) (a : ℤ_[p]ˣ) := extRing t (a : Z)

def embed (t : ℕ) (a : ℤ_[p]ˣ) : whole t a →ₐ[Z] extension t a where
  toRingHom := change p (p^t) (a : Z) (algebraMap Z K)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply Z K (extension t a) c,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.map_of (algebraMap Z K) _ _ _ c

abbrev reduce (t s : ℕ) (a : ℤ_[p]ˣ) : whole t a →+* fiber t s a :=
  change p (p^t) (a : Z) (PadicInt.toZModPow s)

theorem integral_image (a : ℤ_[p]ˣ) (ht : 0 < t) (z : extension t a) :
    IsIntegral Z z ↔ ∃ x, embed t a x = z := by
  constructor
  · intro h
    have sub : Algebra.adjoin Z ({AdjoinRoot.root (trinomial p E (algebraMap Z K ↑a))} :
        Set (extension t a)) ≤ (embed t a).range := by
      apply Algebra.adjoin_le
      rintro _ rfl
      exact ⟨AdjoinRoot.root _, AdjoinRoot.map_root (algebraMap Z K) _ _ (dvd_of_eq (trinomial_map _).symm)⟩
    exact sub (integral_adjoin _ ht h)
  · rintro ⟨x,rfl⟩
    have : Module.Finite Z (whole t a) :=
      Module.Finite.of_basis (standard p (a : Z) (pow_pos (Fact.out : p.Prime).pos t)).b
    exact (Algebra.IsIntegral.isIntegral x).map (embed t a)

/-- The two maps present the entire integer ring and its exact quotient;
the same integral trace specializes in both directions. -/
theorem field_bridge (a : ℤ_[p]ˣ) (ht : 0 < t) (hs : 0 < s) :
    Irreducible (trinomial p E (algebraMap Z K (a : Z))) ∧
    Function.Injective (embed t a) ∧
    (∀ y, IsIntegral Z y ↔ ∃ x, embed t a x = y) ∧
    Function.Surjective (reduce t s a) ∧
    (∀ z, reduce t s a z = 0 ↔ (p:whole t a)^s ∣ z) ∧
    ∀ z, ∃ c : Z, algebraMap Z K c = Algebra.trace K (extension t a) (embed t a z ^ 3) ∧
      PadicInt.toZModPow s c = Algebra.trace R (fiber t s a) (reduce t s a z ^ 3) := by
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  have he : 0 < E := pow_pos pr.pos t
  refine ⟨irreducible _ ht, change_inj he _ (IsFractionRing.injective Z K),
    integral_image a ht, change_surj he _ ?_, ?_, ?_⟩
  · intro y
    exact ⟨(y.val:Z),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  · intro z
    have h : ∀ c, PadicInt.toZModPow s c = 0 ↔ (p:Z)^s ∣ c := by
      intro c
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simpa only [map_pow,map_natCast] using change_kernel he _ _ h z
  · intro z
    refine ⟨Algebra.trace Z _ (z^3), ?_, ?_⟩
    · have h := change_trace he (algebraMap Z K) (z^3)
      rw [map_pow] at h
      exact h.symm
    · have h := change_trace he (PadicInt.toZModPow s) (z^3)
      rw [map_pow] at h
      exact h.symm

end WildTrace
