import RawShift
import UnscaleSix
import ScaleBoth
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

def strip (s : R) : Ideal R where
  carrier := {x | Tiny f s x}
  add_mem' h g := Tiny.add h g
  zero_mem' := tiny0 f _
  smul_mem' a _ h := Tiny.left h a

theorem stripEq (s x y : R) :
    Ideal.Quotient.mk (strip f s) x = Ideal.Quotient.mk (strip f s) y ↔ Tiny f s (x-y) :=
  Ideal.Quotient.eq

theorem stripHeat {δ u a b c d v A B e D : R} {k : ℕ} (hk : 1 ≤ k) (hk' : k < 15)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Tiny f δ ((out u a b c d).coeff (15-j) - (out v A B e D).coeff (15-j))) :
    Tiny f δ (u-v) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Tiny f δ ((raw a b c d).coeff (15-j) - (raw A B e D).coeff (15-j)) := by
  have h1 := h 1 le_rfl hk
  rw [show (15:ℕ)-1=14 by decide,outFirst,outFirst,← mul_sub] at h1
  have tt := h1.of_unit (by norm_num [map_ofNat])
  refine ⟨tt,?_⟩
  let g := Ideal.Quotient.mk (strip f δ)
  have tg : g u = g v := (stripEq ..).mpr tt
  have q := (transRaw (g u) (g a) (g b) (g c) (g d) (g A) (g B) (g e) (g D) hk').mp
  intro j j1 j2
  apply (stripEq ..).mp
  rw [← coeff_map,← coeff_map,mapRaw,mapRaw]
  refine q ?_ j j1 j2
  intro i hi hi'
  have p : g ((out u a b c d).coeff (15-i)) = g ((out v A B e D).coeff (15-i)) := (stripEq ..).mpr (h i hi hi')
  rw [← coeff_map,← coeff_map,mapOut,mapOut,←tg] at p
  exact p

structure Regime (K : Type) [Field K] (k m : ℕ) : Prop where
  low : 10 ≤ k
  high : k ≤ 12
  powers : m = 5 ∨ m = 9
  row11 : m = 9 ∨ 11 ≤ k
  row12 : (¬ ∃ v : K, v^2 = -21) ∨ (m = 5 ∧ 12 ≤ k)

theorem chartTransfer {δ u a b c d v A B e D : R} {k m : ℕ}
    (roots : ∀ x : K, ∃ y, y^3 = x)
    (scale : ∀ a b c d A B C D : R, ∃ z x y u v X Y U V : R, a=z^3*x ∧ b=z^4*y ∧ c=z^5*u ∧ d=z^6*v ∧
      A=z^3*X ∧ B=z^4*Y ∧ C=z^5*U ∧ D=z^6*V ∧
      (f x ≠ 0 ∨ f y ≠ 0 ∨ f u ≠ 0 ∨ f v ≠ 0 ∨ f X ≠ 0 ∨ f Y ≠ 0 ∨ f U ≠ 0 ∨ f V ≠ 0))
    (reg : Regime K k m) (dn : δ ≠ 0)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Tiny f (δ^m) ((out u a b c d).coeff (15-j) - (out v A B e D).coeff (15-j))) :
    (∀ i, Tiny f δ ((F u a b c d).coeff i - (F v A B e D).coeff i)) ∨
    (∀ i, Tiny f δ ((F u a b c d).coeff i - (F v (-A) B (-e) D).coeff i)) := by
  have kl := reg.low
  have kh := reg.high
  have powers := reg.powers
  obtain ⟨tt,hh⟩ := stripHeat f (by omega) (by omega) h
  have h3 : Tiny f (δ^m) (r3 a b c d - r3 A B e D) := by
    have h := hh 3 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow,r1,r2] using h
  have h4 : Tiny f (δ^m) (r4 a b c d - r4 A B e D) := by
    have h := hh 4 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h5 : Tiny f (δ^m) (r5 a b c d - r5 A B e D) := by
    have h := hh 5 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h6 : Tiny f (δ^m) (r6 a b c d - r6 A B e D) := by
    have h := hh 6 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h7 : Tiny f (δ^m) (r7 a b c d - r7 A B e D) := by
    have h := hh 7 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h8 : Tiny f (δ^m) (r8 a b c d - r8 A B e D) := by
    have h := hh 8 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h9 : Tiny f (δ^m) (r9 a b c d - r9 A B e D) := by
    have h := hh 9 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h10 : Tiny f (δ^m) (r10 a b c d - r10 A B e D) := by
    have h := hh 10 (by decide) (by omega)
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h11 (hi : 11 ≤ k) : Tiny f (δ^m) (r11 a b c d - r11 A B e D) := by
    have h := hh 11 (by decide) hi
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have h12 (hi : 12 ≤ k) : Tiny f (δ^m) (r12 a b c d - r12 A B e D) := by
    have h := hh 12 (by decide) hi
    simpa [raw,coeff_C_mul,coeff_X_pow] using h
  have H : (Tiny f δ (a-A) ∧ Tiny f δ (c-e) ∨ Tiny f δ (a+A) ∧ Tiny f δ (c+e)) ∧
      Tiny f δ (b-B) ∧ Tiny f δ (d-D) := by
    obtain ⟨z,x,y,w,t,X,Y,W,T,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,nz⟩ := scale a b c d A B e D
    exact unscaleSix f roots dn nz powers h3 h4 h5 h6 h7 h8 h9 h10
      (reg.row11.imp_right h11) (reg.row12.imp_right fun h => ⟨h.1,h12 h.2⟩)
  obtain ⟨u',hb,hd⟩ := H
  have ht := tt.weaken (dvd_pow_self _ (by omega))
  have eq (A e : R) (ha : Tiny f δ (a-A)) (hc : Tiny f δ (c-e)) (i : ℕ) :
      Tiny f δ ((F u a b c d).coeff i - (F v A B e D).coeff i) := by
    apply (stripEq ..).mp
    rw [←coeff_map,←coeff_map,mapF,mapF,(stripEq ..).mpr ht,(stripEq ..).mpr ha,
      (stripEq ..).mpr hb,(stripEq ..).mpr hc,(stripEq ..).mpr hd]
  rcases u' with ⟨ha,hc⟩|⟨ha,hc⟩
  · exact Or.inl (eq _ _ ha hc)
  exact Or.inr (eq _ _ (by simpa using ha) (by simpa using hc))
end S4
