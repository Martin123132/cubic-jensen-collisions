import Compatible

noncomputable section
namespace WildTrace.Explicit
variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)

def Admissible (a b c : ℤ_[p]ˣ) : Prop := label a = label b * label c ^ 3
def Middle (t s : ℕ) : Prop := t+2 ≤ s ∧ s ≤ 2*t+1

lemma Middle.pos (h : Middle t s) : 0 < s := by unfold Middle at h; omega

lemma coeff_label (W : Digit p t j s) (c : ℤ_[p]ˣ) :
    W.residue (coeff s c) = (label c : ZMod p) := by
  have hs : 0 < s := by have := W.level; omega
  exact digit_label hs (c:ℤ_[p])

lemma admissible_iff (a b : ℤ_[p]ˣ) :
    (∃ c, Admissible a b c) ↔ label a / label b ∈ cubes p := by
  rw [cubes,MonoidHom.mem_range]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨label c,by rw [powMonoidHom_apply,eq_div_iff_mul_eq'']; exact (show label a = _ from hc).symm⟩
  · rintro ⟨u,hu⟩
    obtain ⟨c,rfl⟩ := label_onto u
    rw [powMonoidHom_apply,eq_div_iff_mul_eq''] at hu
    exact ⟨c,hu.symm⟩

lemma coeff_admissible (W : Digit p t j s) {a b c : ℤ_[p]ˣ} (hc : Admissible a b c) :
    W.residue (coeff s a) = W.residue (coeff s b) * W.residue (coeff s c)^3 := by
  rw [coeff_label,coeff_label,coeff_label,← Units.val_pow_eq_pow_val,← Units.val_mul]
  exact congrArg Units.val hc

lemma strong_iff (ht : 0 < t) (hs : 0 < s) (a b c : ℤ_[p]ˣ) (k : ℕ) :
    Strong ht s a b c k ↔
    (scale (coeff s c) (image t s b (ratio ht a b c)) k : fiber t s b)^3 *
      Digit.weight (finiteModel t hs b).x (coeff s b : R) t =
      Digit.weight (finiteModel t hs b).x (coeff s a : R) t := by
  rw [Strong,map_mul,map_pow,reduce_weight,reduce_weight,image_point hs,← reduce_scale]
  rfl

theorem pointwise (hp : 3 < p) (ht : 0 < t) (hs : Middle t s)
    {a b c : ℤ_[p]ˣ} (hc : Admissible a b c) (k : ℕ) :
    Test (Strong ht s a b c k) (p^(s+t-1)) k (label a ≠ label b) ∧
    Test (Works ht hs.pos a b c k) (p^(s-1)) k (label a ≠ label b) := by
  let l := s-(t+1)
  have h := hs.pos
  obtain ⟨hl,hr⟩ := hs
  have W : Digit p t l s := ⟨hp,ht,by dsimp [l]; omega⟩
  have hu := normal_image (s := s) ht a b c
  rw [image_point h] at hu
  have ans := tests (finiteModel t h a) (finiteModel t h b) W (coeff s c) (coeff s b).isUnit
    (coeff_admissible W hc) hu (by dsimp [l]; omega) (by dsimp [l]; omega) k
  rw [coeff_label,coeff_label,Ne,Units.val_inj] at ans
  rw [strong_iff ht h,works_iff,multiplier,reduce_scale]
  exact ans

theorem orders (hp : 3 < p) (ht : 0 < t) (hs : Middle t s)
    {a b c : ℤ_[p]ˣ} (hc : Admissible a b c) (hd : label a ≠ label b) :
    let U := image t s b (ratio ht a b c)
    orderOf U = p^(s+t-1) ∧
    orderOf (Units.map (red R (fiber t s b)).toMonoidHom U) = p^(s-1) := by
  have h := hs.pos
  obtain ⟨hl,hr⟩ := hs
  have W : Digit p t (s-(t+1)) s := ⟨hp,ht,by omega⟩
  have hu := normal_image (s := s) ht a b c
  rw [image_point h] at hu
  have ans := periods (finiteModel t h b) W (coeff s b).isUnit (coeff s c).isUnit
    (coeff_admissible W hc) hu (by omega)
  have hne : W.residue (coeff s a) ≠ W.residue (coeff s b) := by
    rw [coeff_label,coeff_label,Ne,Units.val_inj]; exact hd
  exact ⟨ans.1.2 hne,ans.2.2 hne⟩

end WildTrace.Explicit
