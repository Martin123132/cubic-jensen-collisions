import PowerScale
import HeatCensus

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def time (m : ℕ) (l q : ℝ) := -128*l^2/(m:ℝ)*q^3

theorem time_coe (m : ℕ) (l q : ℝ) :
    (time m l q : ℂ) = tick m l q := by simp [time,tick]

theorem time_bij (m : ℕ) (l : ℝ) (hm : 0 < m) (hl : l ≠ 0) :
    StrictAnti (time m l) ∧ Function.Surjective (time m l) := by
  let c := -128*l^2/(m:ℝ)
  have hc : c < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hl)) (by positivity)
  constructor
  · intro x y h
    exact mul_lt_mul_of_neg_left ((show Odd 3 by decide).strictMono_pow h) hc
  · have hu (u : ℝ) (h : 0 ≤ u) : ∃ x : ℝ, x^3 = u :=
      ⟨_,Real.rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0)⟩
    intro y
    have hv : ∃ x : ℝ, x^3 = y/c := by
      rcases le_total 0 (y/c) with hp | hn
      · exact hu _ hp
      obtain ⟨x,hx⟩ := hu _ (neg_nonneg.mpr hn)
      exact ⟨-x,by rw [show (-x)^3 = -(x^3) by ring,hx,neg_neg]⟩
    obtain ⟨x,hx⟩ := hv
    exact ⟨x,show c*x^3 = y by rw [hx,mul_div_cancel₀ _ hc.ne]⟩

theorem tick_zero_iff {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    (power m l (time m l q)).discr = 0 ↔ (P (q:ℂ) m).discr = 0 := by
  have hl' := Complex.ofReal_ne_zero.mpr hl
  have hq' := Complex.ofReal_ne_zero.mpr hq
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*(l:ℂ)*q/m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl') hq') hn
  rw [time_coe,disc_clock _ _ _ hm hl' hq',mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hb)

theorem time_image {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0)
    {U V : ℝ → Prop} (hu : ∀ q, U q → q ≠ 0)
    (hv : ∀ q, V (time m l q) ↔ U q) :
    {t : ℝ | V t ∧ (power m l t).discr = 0} =
      time m l '' {q : ℝ | U q ∧ (P (q:ℂ) m).discr = 0} := by
  ext t
  obtain ⟨q,rfl⟩ := (time_bij m l hm hl).2 t
  constructor
  · rintro ⟨ht,hd⟩
    have he := (hv q).mp ht
    exact ⟨q,⟨he,(tick_zero_iff hm hl (hu q he)).mp hd⟩,rfl⟩
  · rintro ⟨y,⟨hy,hz⟩,he⟩
    rw [(time_bij m l hm hl).1.injective he] at hy hz
    exact ⟨(hv q).mpr hy,(tick_zero_iff hm hl (hu q hy)).mpr hz⟩

theorem time_pos {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0) (q : ℝ) :
    0 < time m l q ↔ q < 0 := by
  simpa only [show time m l 0 = 0 by simp [time]] using
    (time_bij m l hm hl).1.lt_iff_gt (a := 0) (b := q)

theorem time_neg {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0) (q : ℝ) :
    time m l q < 0 ↔ 0 < q := by
  simpa only [show time m l 0 = 0 by simp [time]] using
    (time_bij m l hm hl).1.lt_iff_gt (a := q) (b := 0)

#print axioms time_bij
#print axioms tick_zero_iff
#print axioms time_image
end CubicAppell.Census
