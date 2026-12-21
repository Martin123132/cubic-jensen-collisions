import Isomorphism

noncomputable section
namespace WildTrace
variable {p t j s : ℕ}
local notation "R" => ZMod (p^s)

def residue (p s : ℕ) (hs : 0 < s) : ZMod (p^s) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ hs.ne') _

def criterion (t s : ℕ) (a b : ZMod p) : Prop :=
  if s ≤ t+1 then True
  else if s ≤ 2*t+1 then ∃ c : ZMod p, a = b*c^3
  else a = b

def number (p t s : ℕ) : ℕ :=
  if s ≤ t+1 then 1 else if s ≤ 2*t+1 then Nat.gcd 3 (p-1) else p-1

variable [Fact p.Prime]
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B)

include M N in
theorem precision (hp : 3 < p) (ht : 0 < t) (hs : 0 < s)
    (ha : IsUnit a) (hb : IsUnit b) :
    Equivalent R A B ↔ criterion t s (residue p s hs a) (residue p s hs b) := by
  unfold criterion
  by_cases h : s ≤ t
  · simp only [show s ≤ t+1 by omega, ↓reduceIte, iff_true]
    exact invisible M N h
  let j := s-(t+1)
  have W : Digit p t j s := ⟨hp,ht,by dsimp [j]; omega⟩
  by_cases h₁ : s ≤ t+1
  · simp only [h₁, ↓reduceIte, iff_true]
    exact Digit.first M N ⟨hp,ht,by omega⟩ ha hb
  by_cases h₂ : s ≤ 2*t+1
  · simp only [h₁, h₂, ↓reduceIte]
    exact W.middle M N ha hb (by dsimp [j]; omega) (by dsimp [j]; omega)
  · simp only [h₁, h₂, ↓reduceIte]
    exact W.final_digit M N ha hb (by dsimp [j]; omega)

include M in
theorem vanishes_iff (hp : 3 < p) (ht : 0 < t) (ha : IsUnit a) :
    (∀ z : A, Algebra.trace R A (z^3) = 0) ↔ s ≤ t := by
  constructor
  · intro h
    by_contra h'
    have W : Digit p t (s-(t+1)) s := ⟨hp,ht,by omega⟩
    obtain ⟨z,hz⟩ := W.cubic_nonzero M ha
    exact hz (h z)
  · intro h z
    rw [M.trace_vanish ((ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p h))]
    rfl

/-- Canonical instantiation: multiplication trace on the quotient by the
actual monic polynomial, with no supplied basis or trace identities. -/
theorem finite_law (hp : 3 < p) (ht : 0 < t) (hs : 0 < s)
    (ha : IsUnit a) (hb : IsUnit b) :
    Equivalent R (Order p (p^t) a) (Order p (p^t) b) ↔
      criterion t s (residue p s hs a) (residue p s hs b) := by
  have : Fact (1 < p^s) := ⟨(Fact.out : p.Prime).one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  have he : 0 < p^t := pow_pos (Fact.out : p.Prime).pos _
  exact precision (standard p a he) (standard p b he) hp ht hs ha hb

theorem finite_vanishes_iff (hp : 3 < p) (ht : 0 < t) (hs : 0 < s)
    (ha : IsUnit a) :
    (∀ z : Order p (p^t) a, Algebra.trace R _ (z^3) = 0) ↔ s ≤ t := by
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  exact vanishes_iff (standard p a (pow_pos pr.pos t)) hp ht ha

end WildTrace
