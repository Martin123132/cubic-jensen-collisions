import Boundary
import Strict

/- Boundary positivity past a double root, for all three signs of heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology Set

private theorem increasing_weight {c : ℝ} (hc : c < 0) (m : ℕ) {x y : ℝ} (h : x < y) :
    weight c m x < weight c m y := by
  unfold weight
  linarith only [mul_lt_mul_of_neg_left h hc]

private theorem decreasing_weight {c : ℝ} (hc : 0 < c) (m : ℕ) {x y : ℝ} (h : x < y) :
    weight c m y < weight c m x := by
  unfold weight
  linarith only [mul_lt_mul_of_pos_left h hc]

theorem past_zero {q a b : ℝ} {m : ℕ} (hp : P q m ≠ 0)
    (ha : energy (gauge q) (P q m) a = 0) (hab : a < b) :
    0 < energy (gauge q) (P q m) b := by
  let c := gauge q
  let p := P q m
  let f := energy c p
  let w := fun x => weight c m x * Real.exp (-2*c*x)
  have hd (x : ℝ) : HasDerivAt f (w x * (p.eval x)^2) x := by
    unfold w
    rw [mul_assoc]
    exact energy_deriv q m x
  have up (h : ∀ x ∈ Ioo a b, 0 < weight c m x) : 0 < f b := by
    have ht := rise (p := p) hp (f := f) (w := w) hd hab
      (fun x hx => mul_pos (h x hx) (Real.exp_pos _))
    exact lt_of_eq_of_lt ha.symm ht
  have down {u v : ℝ} (huv : u < v) (h : ∀ x ∈ Ioo u v, weight c m x < 0) :
      f v < f u :=
    fall (p := p) hp (f := f) (w := w) hd huv
      (fun x hx => mul_neg_of_neg_of_pos (h x hx) (Real.exp_pos _))
  rcases lt_trichotomy c 0 with hc | hc | hc
  · by_cases hw : 0 ≤ weight c m a
    · exact up (fun _ hx => hw.trans_lt (increasing_weight hc m hx.1))
    have hneg : f a < 0 := by
      apply left_tail (f := f) hc (end_limit hc.ne p)
      intro u v hv huv
      exact down huv (fun _ hx =>
        (increasing_weight hc m (hx.2.trans_le hv)).trans (lt_of_not_ge hw))
    exact (hneg.ne ha).elim
  · apply up
    intro x _
    rw [hc]
    simp only [weight,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero]
    positivity
  · by_cases hw : 0 ≤ weight c m b
    · exact up (fun _ hx => hw.trans_lt (decreasing_weight hc m hx.2))
    apply right_tail (f := f) hc (end_limit hc.ne' p)
    intro u v hu huv
    exact down huv (fun _ hx =>
      (decreasing_weight hc m (hu.trans_lt hx.1)).trans (lt_of_not_ge hw))

theorem no_root_right {q a : ℝ} {n : ℕ}
    (hz : (P q (n+2)).eval a = 0)
    (hd : (P q (n+2)).derivative.eval a = 0) {b : ℝ} (hab : a < b) :
    (P q (n+2)).eval b ≠ 0 := by
  have hp : P q (n+2) ≠ 0 := by
    intro he
    have h := noTriple q a n hz hd
    simp [he] at h
  have ha : energy (gauge q) (P q (n+2)) a = 0 := by rw [at_root _ hz,hd]; ring
  intro hb
  have hn := past_zero hp ha hab
  rw [at_root _ hb] at hn
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.exp_pos _).le) (sq_nonneg _))) hn

#print axioms past_zero
#print axioms no_root_right
end CubicAppell.Boundary
