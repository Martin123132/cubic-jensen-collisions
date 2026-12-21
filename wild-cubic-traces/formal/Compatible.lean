import IntegralWeights

noncomputable section
namespace WildTrace.Explicit
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)

def integralBasis (t : ℕ) (a : ℤ_[p]ˣ) :=
  (standard p (a:Z) (pow_pos (Fact.out : p.Prime).pos t)).b

def finiteModel (t : ℕ) (hs : 0 < s) (a : ℤ_[p]ˣ) :
    Model p (p^t) (coeff s a : R) (fiber t s a) := by
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  exact standard p (PadicInt.toZModPow s (a:Z)) (pow_pos pr.pos t)

def transport (t : ℕ) (a b : ℤ_[p]ˣ) : whole t a ≃ₗ[Z] whole t b :=
  (integralBasis t a).equiv (integralBasis t b) (Equiv.refl _)

lemma basis_reduction (hs : 0 < s) (a : ℤ_[p]ˣ) (i : Fin E) :
    reduce t s a (integralBasis t a i) = (finiteModel t hs a).b i := by
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  exact change_basis (p := p) (a := (a:Z)) (pow_pos pr.pos t) (PadicInt.toZModPow s) i

lemma transport_reduction (hs : 0 < s) (a b : ℤ_[p]ˣ) (z : whole t a) :
    reduce t s b (transport t a b z) =
      (finiteModel t hs a).move (finiteModel t hs b) 1 (reduce t s a z) := by
  rw [← (integralBasis t a).sum_repr z]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,transport,Module.Basis.equiv_apply,Equiv.refl_apply]
  unfold reduce
  rw [change_smul,change_smul,map_smul]
  congr 1
  rw [basis_reduction hs b,basis_reduction hs a,Model.basis_pow,Model.basis_pow,
    Model.move_pow _ _ _ i.isLt,Units.val_one,one_smul]

/-- One unit, independent of s. -/
def multiplier (ht : 0 < t) (a b c : ℤ_[p]ˣ) (k : ℕ) : (whole t b)ˣ :=
  scale c (ratio ht a b c) k

def integralMap (ht : 0 < t) (a b c : ℤ_[p]ˣ) (k : ℕ) :
    whole t a ≃ₗ[Z] whole t b :=
  (transport t a b).trans (unitMul Z (multiplier ht a b c k))

def finiteMap (ht : 0 < t) (hs : 0 < s) (a b c : ℤ_[p]ˣ) (k : ℕ) :
    fiber t s a ≃ₗ[R] fiber t s b :=
  substMul (finiteModel t hs a) (finiteModel t hs b)
    (image t s b (multiplier ht a b c k))

theorem compatible (ht : 0 < t) (hs : 0 < s) (a b c : ℤ_[p]ˣ) (k : ℕ) (z : whole t a) :
    reduce t s b (integralMap ht a b c k z) =
      finiteMap ht hs a b c k (reduce t s a z) := by
  change reduce t s b ((multiplier ht a b c k : whole t b) * transport t a b z) = _
  rw [map_mul,transport_reduction hs]
  rfl

/-- The reduced ordinary field trace, with exactly this substitution. -/
def Works (ht : 0 < t) (hs : 0 < s) (a b c : ℤ_[p]ˣ) (k : ℕ) : Prop :=
  ∀ z r, graph t s a z r ↔ graph t s b (finiteMap ht hs a b c k z) r

def Strong (ht : 0 < t) (s : ℕ) (a b c : ℤ_[p]ˣ) (k : ℕ) : Prop :=
  reduce t s b ((multiplier ht a b c k : whole t b)^3 * integralWeight t b b) =
    reduce t s b (integralWeight t b a)

lemma works_iff (ht : 0 < t) (hs : 0 < s) (a b c : ℤ_[p]ˣ) (k : ℕ) :
    Works ht hs a b c k ↔
      Preserves (finiteModel t hs a) (finiteModel t hs b) (image t s b (multiplier ht a b c k)) := by
  constructor
  · intro h z
    exact (graph_iff ht hs _ _ _).mp ((h z _).mp ((graph_iff ht hs _ _ _).mpr rfl))
  · intro h z r
    rw [graph_iff ht hs,graph_iff ht hs]
    exact iff_of_eq (congrArg (· = r) (h z).symm)

lemma image_point (hs : 0 < s) (b : ℤ_[p]ˣ) :
    reduce t s b (theta t b) = (finiteModel t hs b).x := reduce_theta _

end WildTrace.Explicit
