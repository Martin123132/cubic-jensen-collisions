import PowerWindow

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

open scoped ComplexConjugate

/-- For increasing time, a conjugate pair becomes the extreme real pair. -/
def Before (m : ℕ) (l t A R u : ℝ) (x y : ℂ) : Prop :=
  Window m l A R u x y ∧ x.im ≠ 0 ∧ y = conj x ∧
  ∀ z : ℝ, (power m l u).eval (z:ℂ) = 0 → Edge (l*t) A z

def After (m : ℕ) (l t A R u : ℝ) (x y : ℂ) : Prop :=
  Window m l A R u x y ∧ x.im = 0 ∧ y.im = 0 ∧
  ∀ z : ℝ, (power m l u).eval (z:ℂ) = 0 →
    (z:ℂ) = x ∨ (z:ℂ) = y ∨ (Edge (l*t) x.re z ∧ Edge (l*t) y.re z)

variable {m : ℕ} {l t q a r A R : ℝ} {x y : ℂ}

theorem real_preimage (hm : 0 < m) (hb : stretch m l q ≠ 0) (z : ℝ)
    (hz : (power m l (time m l q)).eval (z:ℂ) = 0) :
    ∃ w : ℝ, z = stretch m l q * w ∧ cubic q m w = 0 := by
  obtain ⟨w,rfl⟩ : ∃ w : ℝ, z = stretch m l q * w :=
    ⟨z / stretch m l q,(mul_div_cancel₀ _ hb).symm⟩
  rw [Complex.ofReal_mul,scaled_eval hm] at hz
  exact ⟨w,rfl,(mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb))⟩

theorem before (hm : 0 < m) (hb : stretch m l q ≠ 0)
    (hs : l*t*stretch m l q < 0) (he : Edge (l*t) A (stretch m l q * (a-r)))
    (ho : Split.OffLine x y)
    (hc : ∀ w : ℝ, cubic q m w = 0 → w ≤ a-r)
    (hw : Window m l A R (time m l q) ((stretch m l q:ℂ)*x) ((stretch m l q:ℂ)*y)) :
    Before m l t A R (time m l q) ((stretch m l q:ℂ)*x) ((stretch m l q:ℂ)*y) := by
  refine ⟨hw,?_,?_,?_⟩
  · simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_ne_zero hb ho.1.ne'
  · rw [ho.2.1,map_mul,Complex.conj_ofReal]
  intro z hz
  obtain ⟨w,rfl,hz'⟩ := real_preimage hm hb z hz
  unfold Edge at he ⊢
  rw [← mul_assoc] at he ⊢
  exact he.trans_le (mul_le_mul_of_nonpos_left (hc w hz') hs.le)

theorem after (hm : 0 < m) (hb : stretch m l q ≠ 0)
    (hs : l*t*stretch m l q < 0)
    (ho : Split.Straddles a x y) (hy : a-r < y.re)
    (hc : ∀ w : ℝ, cubic q m w = 0 → (w:ℂ) = x ∨ (w:ℂ) = y ∨ w ≤ a-r)
    (hw : Window m l A R (time m l q) ((stretch m l q:ℂ)*x) ((stretch m l q:ℂ)*y)) :
    After m l t A R (time m l q) ((stretch m l q:ℂ)*x) ((stretch m l q:ℂ)*y) := by
  refine ⟨hw,?_,?_,?_⟩
  · simp [Complex.mul_im,ho.1]
  · simp [Complex.mul_im,ho.2.1]
  intro z hz
  obtain ⟨w,rfl,hz'⟩ := real_preimage hm hb z hz
  rw [Complex.ofReal_mul]
  rcases hc w hz' with e | e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (Or.inl (by rw [e]))
  right; right
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact ⟨flip hs ((e.trans_lt hy).trans (ho.2.2.1.trans ho.2.2.2)),flip hs (e.trans_lt hy)⟩

#print axioms real_preimage
#print axioms before
#print axioms after
end CubicAppell.Transfer
