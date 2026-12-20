import Stretch

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- Signed squared separation. This is not the squared complex norm. -/
def rate (t u : ℝ) (x y : ℂ) : ℂ := (x-y)^2 / ((u:ℂ) - t)

def sec (m : ℕ) (l q s : ℝ) : ℝ :=
  -128*l^2/(m:ℝ) * (s^2+s*q+q^2)

theorem rate_id (m : ℕ) (l q s : ℝ) (x y : ℂ) :
    rate (time m l q) (time m l s) (stretch m l s * x) (stretch m l s * y) =
     (stretch m l s:ℂ)^2 * rate q s x y / (sec m l q s:ℂ) := by
  have he : time m l s - time m l q = (s-q) * sec m l q s := by
    unfold sec time
    ring
  rw [rate,rate,← Complex.ofReal_sub,he,Complex.ofReal_mul,Complex.ofReal_sub,
    ← mul_sub,mul_pow,div_mul_eq_div_div, mul_div_assoc]

theorem rate_constant {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    (sec m l q q:ℂ) ≠ 0 ∧
    (stretch m l q:ℂ)^2 * (-8) / (sec m l q q:ℂ) = 4/(3*(m:ℂ)) := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc := Complex.ofReal_ne_zero.mpr hl
  have hd := Complex.ofReal_ne_zero.mpr hq
  unfold sec stretch
  push_cast
  rw [show (q:ℂ)^2 + q*q + q^2 = 3*q^2 by ring]
  constructor
  · exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hn)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
  field_simp
  ring

theorem rate_limit {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0)
    {s : ℝ → ℝ} {x y : ℝ → ℂ} (hs : Tendsto s (𝓝[>] 0) (𝓝 q))
    (h : Tendsto (fun h => rate q (s h) (x h) (y h)) (𝓝[>] 0) (𝓝 (-8))) :
    Tendsto (fun h => rate (time m l q) (time m l (s h))
      (stretch m l (s h) * x h) (stretch m l (s h) * y h))
      (𝓝[>] 0) (𝓝 (4/(3*(m:ℂ)))) := by
  have hc : Continuous (fun v => (stretch m l v:ℂ)) := by unfold stretch; fun_prop
  have hd : Continuous (fun v => (sec m l q v:ℂ)) := by unfold sec; fun_prop
  obtain ⟨hne,hval⟩ := rate_constant hm hl hq
  rw [← hval]
  simp only [rate_id]
  exact ((((hc.tendsto q).comp hs).pow 2).mul h).div ((hd.tendsto q).comp hs) hne

#print axioms rate_id
#print axioms rate_constant
#print axioms rate_limit
end CubicAppell.Transfer
