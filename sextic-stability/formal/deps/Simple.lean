import Exceptional
import Mathlib.FieldTheory.Separable

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]


def modelDeriv (x w v : K) : K :=
  15*x^14 + 240*w^3*x^11 + 11700*w^6*x^8 + 108000*w^9*x^5 +
    3*(164880-118560*v)*w^12*x^2

def bezA (x w v : K) : K :=
  w^12*(49506269612479758000*v - 9905062097081526966000) +
  w^9*x^3*(-190957721849474112000*v - 152951281673700726000) +
  w^6*x^6*(-17702745728649918300*v - 31808033124029730900) +
  w^3*x^9*(-391673871322162260*v - 559713110353948980) +
  x^12*(-21649172265614985*v - 45519528641962905)

def bezB (x w v : K) : K :=
  w^12*x*(3772029481632747522000 - 65422044303687786000*v) +
  w^9*x^4*(29912351482465062000*v +
  36859472765982276000) +
  w^6*x^7*(1942764251137266700*v +
  3653586041745374100) +
  w^3*x^10*(31884704025641480*v +
  49452748328120040) +
  x^13*(1443278151040999*v +
  3034635242797527)

/-- A homogeneous Bezout certificate valid for both choices of v. -/
lemma bezout_model (x w v : K) (hv : v^2 = -21) :
    bezA x w v * model x w v + bezB x w v * modelDeriv x w v =
      9898207382827491307200000000 * w^27 := by
  unfold bezA bezB model modelDeriv
  linear_combination
    (-247135297905498951936000*w^27 +
     18353110340152646383104000*w^24*x^3 +
     12089094433867897858713600*w^21*x^6 +
     1409790380709871527793920*w^18*x^9 +
     35204175324065345944320*w^15*x^12 +
     2053380691049050097280*w^12*x^15) * hv

lemma model_derivative (t w v : K) :
    derivative (model (X+C t) (C w) (C v)) = modelDeriv (X+C t) (C w) (C v) := by
  have h : model (X+C t) (C w) (C v) =
      (model X (C w) (C v)).comp (X+C t) := by
    unfold model
    simp only [add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,ofNat_comp]
    norm_num
  rw [h,derivative_comp]
  unfold model modelDeriv
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_X,derivative_C,
    derivative_ofNat,derivative_pow,add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,
    ofNat_comp,zero_comp,one_comp]
  norm_num
  simp only [C_ofNat]
  ring

section
variable {L : Type} [Field L] [CharZero L]

theorem simple_model (t l v : L) (hl : l ≠ 0) (hv : v^2 = -21) :
    Squarefree (model (X+C t) (C l^2) (C v)) := by
  have hv' : C v^2 = (-21 : L[X]) := by rw [← map_pow,hv,map_neg,C_ofNat]
  have hn : (9898207382827491307200000000 : L) * (l^2)^27 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ hl))
  let s := C ((9898207382827491307200000000 * (l^2)^27 : L)⁻¹)
  have hz : s * ((9898207382827491307200000000 : L[X]) * (C l^2)^27) = 1 := by
    unfold s
    rw [← C_ofNat, ← map_pow, ← map_pow, ← map_mul, ← map_mul, inv_mul_cancel₀ hn, map_one]
  apply Polynomial.Separable.squarefree
  rw [separable_def', ← map_pow, model_derivative, map_pow]
  refine ⟨s * bezA (X+C t) (C l^2) (C v), s * bezB (X+C t) (C l^2) (C v), ?_⟩
  rw [mul_assoc, mul_assoc s (bezB ..), ← mul_add, bezout_model _ _ _ hv', hz]

theorem exceptional_squarefree {p q : L[X]} (h : Exceptional p q) :
    Squarefree (record p) ∧ Squarefree (record q) := by
  obtain ⟨t,l,v,hl,hv,hp,hq⟩ := exceptional_records h
  rw [hp,hq]
  exact ⟨simple_model t l v hl hv,simple_model t l (-v) hl (by rw [neg_sq,hv])⟩

end
end Sextic
