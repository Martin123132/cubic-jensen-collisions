import Transport

noncomputable section
namespace WildTrace.Explicit
open Digit

def scale {S D : Type*} [CommRing S] [CommRing D] [Algebra S D]
    (c : Sˣ) (u : Dˣ) (k : ℕ) : Dˣ :=
  Units.map (algebraMap S D).toMonoidHom c * u^k

lemma scale_val {S D : Type*} [CommRing S] [CommRing D] [Algebra S D]
    (c : Sˣ) (u : Dˣ) (k : ℕ) :
    (scale c u k : D) = algebraMap S D (c:S) * (u:D)^k := by
  rw [scale,Units.val_mul,Units.val_pow_eq_pow_val]; rfl

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod (p^s)) A] [Algebra (ZMod (p^s)) B]
    {a b : ZMod (p^s)} (M : Model p (p^t) a A) (N : Model p (p^t) b B)
    (W : Digit p t j s) (c : (ZMod (p^s))ˣ) {u : Bˣ}
local notation "π" => red R B

omit [Fact p.Prime] in
include W in
lemma test_map {D : Type*} [CommRing D] (f : B →+* D) (hb : IsUnit b)
    (hu : Normal N.x a b c t u) (k : ℕ) :
    f ((scale c u k : B)^3 * weight N.x b t) = f (weight N.x a t) ↔
      (f (u:B))^(3*k) = f (u:B) := by
  let d := (algebraMap R B (c:R))^3 * weight N.x b t
  have hd : IsUnit (f d) :=
    (((c.isUnit.map (algebraMap R B)).pow 3).mul (W.weight_unit N hb)).map f
  have h : (scale c u k : B)^3 * weight N.x b t = (u:B)^(3*k) * d := by
    rw [scale_val,mul_pow,Nat.mul_comm 3,pow_mul]
    dsimp [d]
    ring
  rw [h,← (show (u:B)*d = weight N.x a t from hu),map_mul,map_mul f (u:B),map_pow]
  exact hd.mul_left_inj

/-- An exact test for the chosen exponent k. The reverse implication is
qualified only by distinct labels, not by a special choice of c. -/
def Test (P : Prop) (q k : ℕ) (distinct : Prop) : Prop :=
  ((3*k ≡ 1 [MOD q]) → P) ∧ (distinct → (P ↔ 3*k ≡ 1 [MOD q]))

omit [Fact p.Prime] in
lemma test_of_bound {D : Type*} [CommRing D] {v : Dˣ} {P distinct : Prop}
    {k n : ℕ} (h : Bound v (p^n) distinct) (he : P ↔ (v:D)^(3*k) = (v:D)) :
    Test P (p^n) k distinct :=
  ⟨fun hk => he.mpr (sufficient h.1 hk),fun hd => he.trans (exact_index (h.2 hd))⟩

include W in
theorem tests (hb : IsUnit b) (hc : W.residue a = W.residue b * W.residue c ^ 3)
    (hu : Normal N.x a b c t u) (hj : 0 < j) (hjt : j ≤ t) (k : ℕ) :
    Test ((scale c u k : B)^3 * weight N.x b t = weight N.x a t)
      (p^(s+t-1)) k (W.residue a ≠ W.residue b) ∧
    Test (Preserves M N (scale c u k)) (p^(s-1)) k (W.residue a ≠ W.residue b) := by
  obtain ⟨h₁,h₂⟩ := periods N W hb c.isUnit hc hu hj
  refine ⟨test_of_bound h₁ (test_map N W c (RingHom.id B) hb hu k), test_of_bound h₂ ?_⟩
  exact (preserves_iff M N W hjt hb _).trans (test_map N W c π hb hu k)

end WildTrace.Explicit
