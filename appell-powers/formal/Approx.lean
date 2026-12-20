import Ladder

/- The approximation uses only evaluations at the fixed point a. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Polynomial

def Law (q a c : ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, z (j+2) = (8*q + (a-4*q^2)*c)*z (j+1) +
    (-4*a - 4*q*(a-4*q^2)*c + j*c)*z j -
    j*(4+4*q*c)*z (j-1)

private theorem normalize {q a c : ℂ} {y : ℕ → ℂ}
    (hy : y 0 ≠ 0) (hs : Signs a y) (hl : Law q a c y) :
    ∃ z : ℕ → ℂ, ‖(z 0,z 1)‖ = 1 ∧ Signs a z ∧ Law q a c z := by
  let r := ‖(y 0,y 1)‖⁻¹
  have hn : (y 0,y 1) ≠ (0,0) := fun e => hy (congrArg Prod.fst e)
  have hnorm : ‖(y 0,y 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  refine ⟨fun j => (r:ℂ)*y j, ?_, ?_, ?_⟩
  · change ‖(r:ℂ) • (y 0,y 1)‖ = 1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ r by unfold r; positivity)]
    exact inv_mul_cancel₀ hnorm
  · intro j
    refine ⟨scaled a r _ _ (hs j).1,?_⟩
    intro b
    have he (v w : ℂ) : (r:ℂ)*v - b*((r:ℂ)*w) = (r:ℂ)*(v-b*w) := by ring
    rw [he,he]
    exact scaled _ _ _ _ ((hs j).2 b)
  · intro j
    dsimp only
    rw [hl j]; ring

def slope (i : ℕ) : ℝ := 1/((i:ℝ)+1)
def shift (q : ℝ) (i : ℕ) : ℝ := -8*((i:ℝ)+1)-4*q^2*slope i
def tilt (q : ℝ) (i : ℕ) : ℝ := 4*((i:ℝ)+1)+4*q
def level (i : ℕ) : ℕ := 16*(i+1)^3

private theorem coeffs (q : ℝ) (a : ℂ) (i : ℕ) :
    (A (slope i) (shift q i) (tilt q i)).eval a = 8*q+(a-4*(q:ℂ)^2)*slope i ∧
    (B (slope i) (shift q i) (tilt q i) (level i)).eval a =
      -4*a - 4*q*(a-4*(q:ℂ)^2)*slope i ∧
    (tilt q i:ℂ)*slope i = 4+4*(q:ℂ)*slope i := by
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  simp only [A,B,line,level,tilt,shift,slope,eval_add,eval_mul,eval_C,eval_X,
    eval_neg,eval_pow,eval_ofNat]
  push_cast
  refine ⟨by ring,?_,?_⟩ <;> field_simp
  ring

theorem approximants (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) (i : ℕ) :
    ∃ z : ℕ → ℂ, ‖(z 0,z 1)‖ = 1 ∧ Signs a z ∧ Law q a (slope i) z := by
  have hc : 0 < slope i := by unfold slope; positivity
  let p := H (slope i) (shift q i) (level i)
  let t := tilt q i
  apply normalize (y := fun j => (row t p j).eval a)
  · rw [row.eq_1]
    exact H_ne hc (shift q i) (level i) a ha
  · exact row_signs t (H_safe hc (shift q i) (level i)) ha
  · intro j
    obtain ⟨hA,hB,hc'⟩ := coeffs q a i
    dsimp only [t,p]
    rw [finite_row]
    simp only [eval_sub,eval_add,eval_mul,eval_C,hA,hB]
    rw [mul_assoc (j:ℂ) (tilt q i:ℂ),hc']

#print axioms approximants
end CubicAppell.Edge
