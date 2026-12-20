import PackFive

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

-- Both geometric roots of z^2 + 5z + 1 supply contacts after rotation.
private theorem rotated (z w : F) (h53 : (53:F) = 0)
    (hz : z^2+5*z+1 = 0) (hw : w^3 = 1) :
    f (-(w^2)) (w*z) = 0 ∧ g (-(w^2)) (w*z) = 0 := by
  have hf : f (-1) z = 0 := by
    unfold f
    linear_combination (z^2+5*z+1)*(z-10)*hz + (z^3+5*z^2+3*z)*h53
  have hg : g (-1) z = 0 := by
    unfold g
    linear_combination (z^2-5*z+12)*hz - z*h53
  unfold f at hf
  unfold g at hg
  constructor
  · unfold f
    linear_combination w^2*hf + (w^2*(z^5-20*z^3+60*z))*hw
  · unfold g
    linear_combination w*hg + (w*(z^4-12*z^2+12))*hw

theorem two53 [IsAlgClosed F] {q : F} (hc : ringChar F = 53) (hq : q^3 = -1) :
    1 < (sites (poly q 5)).card := by
  have hv : Valid F 5 := Or.inr (by omega)
  have h53 : (53:F) = 0 := by
    have h := (ringChar.spec F 53).mpr (show ringChar F ∣ 53 by rw [hc])
    simpa using h
  have h2 : (2:F) ≠ 0 := by simpa using hv.nz (k:=2) (by decide) (by decide)
  have h21 : (21:F) ≠ 0 := by
    have hh : Valid F 21 := Or.inr (by omega)
    simpa using hh.nz (k:=21) (by decide) (by decide)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (21:F) (show 0 < 2 by decide)
  let x := (r-5)/2
  let y := (-r-5)/2
  have hx : x^2+5*x+1 = 0 := by
    unfold x
    field_simp
    linear_combination hr
  have hy : y^2+5*y+1 = 0 := by
    unfold y
    field_simp
    linear_combination hr
  have hxy : x ≠ y := by
    intro he
    have h : r = 0 := by
      calc
        _ = x-y := by unfold x y; field_simp; ring
        _ = 0 := sub_eq_zero.mpr he
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hr
    exact h21 hr.symm
  let w := q^2
  have hw : w^3 = 1 := by unfold w; rw [← pow_mul,mul_comm,pow_mul,hq]; ring
  have hn : w ≠ 0 := by intro e; rw [e,zero_pow (by decide : 3 ≠ 0)] at hw; exact zero_ne_one hw
  have he : -(w^2) = q := by unfold w; linear_combination -q*hq
  have hit (z : F) (hz : z^2+5*z+1 = 0) : w*z ∈ sites (poly q 5) := by
    apply (five hv).mpr
    rw [← he]
    exact rotated z w h53 hz hw
  exact Finset.one_lt_card.mpr ⟨_,hit x hx,_,hit y hy, fun h => hxy (mul_left_cancel₀ hn h)⟩

end Packing
