import PackFamily

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]
open CubicAppell.Census

def f (q x : F) := x^5+20*q*x^3+5*x^2+60*q^2*x+10*q
def g (q x : F) := x^4+12*q*x^2+2*x+12*q^2

theorem five {q x : F} (hv : Valid F 5) :
    x ∈ sites (poly q 5) ↔ f q x = 0 ∧ g q x = 0 := by
  have h4 : (4:F) ≠ 0 := by simpa using hv.nz (k:=4) (by decide) (by decide)
  have h5 : (5:F) ≠ 0 := by simpa using hv.nz (k:=5) (by decide) (by decide)
  have eval5 : (Q q (1/4) 5).eval x = f q x := by
    norm_num [Q,f]
    field_simp
    ring
  have eval4 : (Q q (1/4) 4).eval x = g q x := by
    norm_num [Q,g]
    field_simp
    ring
  rw [mem_sites (shape q 5).1.ne_zero]
  unfold poly
  rw [eval5,diff q _ 4,eval_mul,eval_C,eval4]
  norm_num [h5]

def slope (q : F) := 73728*q^6+4032*q^3-54
def offset (q : F) := 72*q^2*(384*q^3+13)

-- A subresultant identity, with no division by a heat-dependent coefficient.
theorem linear {q x : F} (hv : Valid F 5) (h : x ∈ sites (poly q 5)) :
    slope q * x + offset q = 0 := by
  obtain ⟨hf,hg⟩ := (five hv).mp h
  have e : slope q * x + offset q =
      (2304*q^4+384*q^3*x^2-192*q^2*x+126*q+9*x^2)*(f q x-x*g q x)
      + (-3072*q^4*x+384*q^3-72*q*x-27)*g q x := by
    unfold slope offset f g
    ring
  rw [e,hf,hg]
  ring

theorem only53 {q : F} (hv : Valid F 5) (h : 1 < (sites (poly q 5)).card) :
    ringChar F = 53 ∧ q^3 = -1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  have e := linear hv hx
  have e' := linear hv hy
  have hs : slope q = 0 := by
    have hmul : slope q*(x-y) = 0 := by linear_combination e-e'
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hxy)
  have ho : offset q = 0 := by rw [hs,zero_mul,zero_add] at e; exact e
  have h2 : (2:F) ≠ 0 := by simpa using hv.nz (k:=2) (by decide) (by decide)
  have h3 : (3:F) ≠ 0 := by simpa using hv.nz (k:=3) (by decide) (by decide)
  have hq : q ≠ 0 := by
    intro hz
    have h54 : (54:F) ≠ 0 := by convert mul_ne_zero h2 (pow_ne_zero 3 h3) using 1; norm_num
    simp [slope,hz,h54] at hs
  have h72 : (72:F) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3) using 1
    norm_num
  have hu := (mul_eq_zero.mp ho).resolve_left (mul_ne_zero h72 (pow_ne_zero 2 hq))
  have h53 : (53:F) = 0 := by
    apply mul_left_cancel₀ h2
    rw [mul_zero]
    unfold slope at hs
    linear_combination (192*q^3+4)*hu - hs
  have hd : ringChar F ∣ 53 := (ringChar.spec F 53).mp (by simpa using h53)
  have hc : ringChar F = 53 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 53)).mp hd with h1 | h1
    · unfold Valid at hv; omega
    exact h1
  have h384 : (384:F) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 7 h2) h3 using 1
    norm_num
  refine ⟨hc,?_⟩
  apply mul_left_cancel₀ h384
  linear_combination hu + 7*h53

end Packing
