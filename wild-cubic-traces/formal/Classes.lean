import Precision
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace WildTrace
variable {p t s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)

def label (a : ℤ_[p]ˣ) : (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom a

lemma label_onto : Function.Surjective (label (p := p)) := by
  intro u
  let x : ℤ_[p] := (u : ZMod p).val
  have hx : PadicInt.toZMod x = u := by
    dsimp [x]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hu : IsUnit x := by
    by_contra h
    have hz := (IsLocalRing.mem_maximalIdeal x).mpr h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hx] at hz
    exact u.ne_zero hz
  exact ⟨hu.unit,Units.ext hx⟩

lemma digit_label (hs : 0 < s) (x : ℤ_[p]) :
    residue p s hs (PadicInt.toZModPow s x) = PadicInt.toZMod x := by
  let n := (PadicInt.toZModPow s x).val
  have hn : PadicInt.toZModPow s x = (n:R) := (ZMod.natCast_zmod_val _).symm
  have hk : x - (n:ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow s) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  have h : x - (n:ℤ_[p]) ∈ RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact dvd_trans (dvd_pow_self _ hs.ne') hk
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h
  rw [hn, map_natCast, h]

abbrev fiber (t s : ℕ) (a : ℤ_[p]ˣ) :=
  Order p (p^t) (PadicInt.toZModPow s (a : ℤ_[p]))

/-- Actual orbits of the raw multiplication trace cubics, not orbits
postulated from their labels. -/
def orbits (p : ℕ) [Fact p.Prime] (t s : ℕ) : Setoid ℤ_[p]ˣ where
  r a b := Equivalent (ZMod (p^s)) (fiber t s a) (fiber t s b)
  iseqv := by
    constructor
    · intro a
      exact ⟨LinearEquiv.refl _ _,fun _ => rfl⟩
    · intro a b
      rintro ⟨F,hF⟩
      exact ⟨F.symm,fun x => by simpa using (hF (F.symm x)).symm⟩
    · intro a b c
      rintro ⟨F,hF⟩ ⟨G,hG⟩
      exact ⟨F.trans G,fun x => (hG (F x)).trans (hF x)⟩

theorem law (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) (a b : ℤ_[p]ˣ) :
    (orbits p t s).r a b ↔ criterion t s (label a : ZMod p) (label b : ZMod p) := by
  have h := finite_law hp ht hs (a.isUnit.map (PadicInt.toZModPow s))
    (b.isUnit.map (PadicInt.toZModPow s))
  rw [digit_label, digit_label] at h
  exact h

lemma quotient_size {I Y : Type*} (S : Setoid I) (f : I → Y) (onto : Function.Surjective f)
    (h : ∀ x y, S.r x y ↔ f x = f y) : Nat.card (Quotient S) = Nat.card Y := by
  let g : Quotient S → Y := Quotient.lift f (fun x y => (h x y).mp)
  have inj : Function.Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun he => Quotient.sound ((h x y).mpr he)
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨Quotient.mk S x,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)

abbrev cubes (p : ℕ) [Fact p.Prime] :=
  (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range

lemma cube_class (a b : (ZMod p)ˣ) :
    (∃ c : ZMod p, (a:ZMod p) = b*c^3) ↔
      (QuotientGroup.mk' (cubes p)) a = (QuotientGroup.mk' (cubes p)) b := by
  change _ ↔ (a : (ZMod p)ˣ ⧸ cubes p) = ↑b
  rw [QuotientGroup.eq_iff_div_mem, MonoidHom.mem_range]
  constructor
  · rintro ⟨c,hc⟩
    have hn : c ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero] at hc
      exact a.ne_zero hc
    refine ⟨Units.mk0 c hn, ?_⟩
    rw [eq_div_iff_mul_eq'']
    exact Units.ext (by rw [Units.val_mul,powMonoidHom_apply,Units.val_pow_eq_pow_val]; exact hc.symm)
  · rintro ⟨u,hu⟩
    rw [powMonoidHom_apply, eq_div_iff_mul_eq''] at hu
    exact ⟨u,by rw [← hu, Units.val_mul, Units.val_pow_eq_pow_val]⟩

theorem class_count (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) :
    Nat.card (Quotient (orbits p t s)) = number p t s := by
  have hcard : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  unfold number
  split
  next h =>
    have he := quotient_size (orbits p t s) (fun _ => ()) (by intro y; exact ⟨1,rfl⟩)
      (fun x y => by rw [law hp ht hs]; simp [criterion,h])
    simpa using he
  next h =>
    split
    next h' =>
      let q := QuotientGroup.mk' (cubes p)
      rw [quotient_size (orbits p t s) (q ∘ label)
        ((QuotientGroup.mk'_surjective (cubes p)).comp label_onto)
        (fun x y => by rw [law hp ht hs]; simpa only [criterion,h,h',↓reduceIte,Function.comp_apply,q] using cube_class (label x) (label y))]
      rw [← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range, hcard, Nat.gcd_comm]
    next h' =>
      rw [quotient_size (orbits p t s) label label_onto
        (fun x y => by rw [law hp ht hs]; simp [criterion,h,h',Units.ext_iff])]
      exact hcard

theorem sharp (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) :
    Nat.card (Quotient (orbits p t s)) = p-1 ↔ 2*t+2 ≤ s := by
  have hp4 : p ≠ 4 := by
    intro h
    exact (by decide : ¬Nat.Prime 4) (h ▸ (Fact.out : p.Prime))
  have h₃ := Nat.gcd_le_left (p-1) (by decide : 0 < 3)
  rw [class_count hp ht hs,number]
  split_ifs <;> omega

end WildTrace
