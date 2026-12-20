import Stretch

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- The other real roots x lie strictly above a for w positive and
    strictly below a for w negative. -/
def Edge (w a x : ℝ) : Prop := w*a < w*x

theorem edge_iff {w a x : ℝ} (hw : w ≠ 0) :
    Edge w a x ↔ (0 < w → a < x) ∧ (w < 0 → x < a) := by
  unfold Edge
  rcases hw.lt_or_gt with h | h
  · refine ⟨fun he => ⟨fun hp => False.elim (h.not_ge hp.le),fun _ => ?_⟩,
      fun he => mul_lt_mul_of_neg_left (he.2 h) h⟩
    exact lt_of_not_ge (fun hg => he.not_ge (mul_le_mul_of_nonpos_left hg h.le))
  · simp [mul_lt_mul_iff_right₀ h,h,not_lt.mpr h.le]

theorem flip {w B a x : ℝ} (hs : w*B < 0) (hx : x < a) :
    Edge w (B*a) (B*x) := by
  unfold Edge
  rw [← mul_assoc,← mul_assoc]
  exact mul_lt_mul_of_neg_left hx hs

def Contact (m : ℕ) (l t a : ℝ) : Prop :=
  (power m l t).eval (a:ℂ) = 0 ∧ (power m l t).derivative.eval (a:ℂ) = 0 ∧
  (power m l t).derivative.derivative.eval (a:ℂ) ≠ 0 ∧
  ∀ z : ℂ, (power m l t).eval z = 0 → z ≠ (a:ℂ) →
    (power m l t).derivative.eval z ≠ 0 ∧ (z.im = 0 → Edge (l*t) a z.re)

theorem transfer_contact {n : ℕ} {l q a : ℝ} (hl : l ≠ 0) (hq : q ≠ 0)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    Contact (n+2) l (time (n+2) l q) (stretch (n+2) l q * a) := by
  have hn : 0 < n+2 := by omega
  have hb := stretch_ne hn hl hq
  have hc := Complex.ofReal_ne_zero.mpr hb
  obtain ⟨_,h2,ho⟩ := collision_location q n a hz hd
  unfold Contact
  rw [Complex.ofReal_mul,scaled_eval hn,scaled_first,scaled_second,hz,hd,mul_zero,mul_zero]
  refine ⟨rfl,rfl,mul_ne_zero (pow_ne_zero _ hc) h2,?_⟩
  intro z
  obtain ⟨x,rfl⟩ : ∃ x : ℂ, z = stretch (n+2) l q * x :=
    ⟨z / stretch (n+2) l q,(mul_div_cancel₀ _ hc).symm⟩
  rw [scaled_eval hn,scaled_first]
  intro hx hne
  obtain ⟨hx',he⟩ := ho x ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hc))
    (fun e => hne (by rw [e]))
  refine ⟨mul_ne_zero (pow_ne_zero _ hc) hx',?_⟩
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero] at he ⊢
  intro him
  exact flip (opposite hn hl hq) (he ((mul_eq_zero.mp him).resolve_left hb))

theorem simple_transfer {n : ℕ} {l q : ℝ} (hb : stretch (n+1) l q ≠ 0)
    (hs : Split.SimpleAt (n+1) q) : ∀ z : ℂ,
    (power (n+1) l (time (n+1) l q)).eval z = 0 →
    (power (n+1) l (time (n+1) l q)).derivative.eval z ≠ 0 := by
  have hc := Complex.ofReal_ne_zero.mpr hb
  intro z
  obtain ⟨x,rfl⟩ : ∃ x : ℂ, z = stretch (n+1) l q * x :=
    ⟨z / stretch (n+1) l q,(mul_div_cancel₀ _ hc).symm⟩
  rw [scaled_eval (by omega),scaled_first]
  intro hx
  exact mul_ne_zero (pow_ne_zero _ hc) (hs _ ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hc)))

#print axioms edge_iff
#print axioms flip
#print axioms transfer_contact
#print axioms simple_transfer
end CubicAppell.Transfer
