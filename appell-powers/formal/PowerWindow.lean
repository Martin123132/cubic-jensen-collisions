import PowerEdge

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- Fixed centre A, fixed radius R and a moving time u. -/
def Window (m : ℕ) (l A R u : ℝ) (x y : ℂ) : Prop :=
  dist x (A:ℂ) < R ∧ dist y (A:ℂ) < R ∧ x ≠ y ∧
  (∀ z : ℂ, (power m l u).eval z = 0 → (power m l u).derivative.eval z ≠ 0) ∧
  ∀ z : ℂ, dist z (A:ℂ) < R → ((power m l u).eval z = 0 ↔ z = x ∨ z = y)

def Fits (B a r A R : ℝ) : Prop :=
  R + dist ((B:ℂ)*a) (A:ℂ) < |B| * r

theorem fits_pull {B a r A R : ℝ} {z : ℂ} (hf : Fits B a r A R)
    (hz : dist ((B:ℂ)*z) (A:ℂ) < R) : dist z (a:ℂ) < r := by
  by_contra! h
  have he := dist_triangle ((B:ℂ)*z) (A:ℂ) ((B:ℂ)*a)
  rw [dist_comm (A:ℂ) ((B:ℂ)*a)] at he
  have hd : dist ((B:ℂ)*z) ((B:ℂ)*a) = |B| * dist z (a:ℂ) := by
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,dist_eq_norm]
  rw [hd] at he
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg B)).not_gt
    (lt_of_le_of_lt he ((add_lt_add_left hz _).trans hf))

theorem window {n : ℕ} {l q a r A R : ℝ} {x y : ℂ}
    (hp : Split.PairAt (n+1) a r q x y) (hb : stretch (n+1) l q ≠ 0)
    (hf : Fits (stretch (n+1) l q) a r A R)
    (hx : dist ((stretch (n+1) l q:ℂ)*x) (A:ℂ) < R)
    (hy : dist ((stretch (n+1) l q:ℂ)*y) (A:ℂ) < R) :
    Window (n+1) l A R (time (n+1) l q)
      ((stretch (n+1) l q:ℂ)*x) ((stretch (n+1) l q:ℂ)*y) := by
  have hc := Complex.ofReal_ne_zero.mpr hb
  refine ⟨hx,hy,fun he => hp.2.2.1 (mul_left_cancel₀ hc he),simple_transfer hb hp.2.2.2.1,?_⟩
  intro z
  obtain ⟨u,rfl⟩ : ∃ u : ℂ, z = stretch (n+1) l q * u :=
    ⟨z / stretch (n+1) l q,(mul_div_cancel₀ _ hc).symm⟩
  intro hu
  have eq (s t : ℂ) : (stretch (n+1) l q:ℂ)*s = (stretch (n+1) l q:ℂ)*t ↔ s=t :=
    ⟨mul_left_cancel₀ hc, fun he => by rw [he]⟩
  rw [scaled_eval (by omega),mul_eq_zero,or_iff_right (pow_ne_zero _ hc),
    hp.2.2.2.2 _ (fits_pull hf hu),eq,eq]

theorem Window.roots {m : ℕ} {l A R u : ℝ} {x y : ℂ} (h : Window m l A R u x y) :
    (power m l u).eval x = 0 ∧ (power m l u).eval y = 0 :=
  ⟨(h.2.2.2.2 x h.1).mpr (Or.inl rfl),(h.2.2.2.2 y h.2.1).mpr (Or.inr rfl)⟩

#print axioms fits_pull
#print axioms window
#print axioms Window.roots
end CubicAppell.Transfer
