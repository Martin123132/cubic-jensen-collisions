import PowerSides
import PowerRate

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- A single isolation disk and orientation for all nearby heat values s. -/
def Ready (m : ℕ) (l t a r A R s : ℝ) : Prop :=
  stretch m l s ≠ 0 ∧ l*t*stretch m l s < 0 ∧
  Edge (l*t) A (stretch m l s * (a-r)) ∧ Fits (stretch m l s) a r A R

theorem ready {m : ℕ} {l q r : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0)
    (a : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ s in 𝓝 q,
      Ready m l (time m l q) a r (stretch m l q*a) R s := by
  let B := stretch m l
  let w := l*time m l q
  let A := B q * a
  let R := |B q| * r / 2
  have hn : B q ≠ 0 := stretch_ne hm hl hq
  have hs : w * B q < 0 := opposite hm hl hq
  have hp := mul_pos (abs_pos.mpr hn) hr
  have he : w*A < w*(B q*(a-r)) := flip hs (sub_lt_self a hr)
  have hf : R + dist ((B q:ℂ)*a) (A:ℂ) < |B q| * r := by
    rw [show (A:ℂ) = (B q:ℂ)*a by simp [A],dist_self,add_zero]
    exact half_lt_self hp
  obtain ⟨c,hc,hc'⟩ := exists_between hf
  have hB : Continuous B := by unfold B stretch; fun_prop
  have h1 : Continuous (fun s => w*B s) := by fun_prop
  have h2 : Continuous (fun s => w*(B s*(a-r))) := by fun_prop
  have h3 : Continuous (fun s => R + dist ((B s:ℂ)*a) (A:ℂ)) := by fun_prop
  have h4 : Continuous (fun s => |B s| * r) := by fun_prop
  refine ⟨R,half_pos hp,?_⟩
  filter_upwards [(hB.tendsto q).eventually (eventually_ne_nhds hn),
    (h1.tendsto q).eventually (gt_mem_nhds hs),
    (h2.tendsto q).eventually (lt_mem_nhds he),
    (h3.tendsto q).eventually (gt_mem_nhds hc),
    (h4.tendsto q).eventually (lt_mem_nhds hc')]
      with s hne hng hedge hfit hfit'
  exact ⟨hne,hng,hedge,hfit.trans hfit'⟩

def Precise (m : ℕ) (t A ε u : ℝ) (x y : ℂ) : Prop :=
  dist x (A:ℂ) < ε ∧ dist y (A:ℂ) < ε ∧ dist (rate t u x y) (4/(3*(m:ℂ))) < ε

def imageRoot (m : ℕ) (l : ℝ) (s : ℝ → ℝ) (x : ℝ → ℂ) (h : ℝ) : ℂ :=
  stretch m l (s h) * x h

theorem precise {m : ℕ} {l q a ε : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0)
    {s : ℝ → ℝ} {x y : ℝ → ℂ} (hs : Tendsto s (𝓝[>] 0) (𝓝 q))
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (a:ℂ))) (hy : Tendsto y (𝓝[>] 0) (𝓝 (a:ℂ)))
    (hg : Tendsto (fun h => rate q (s h) (x h) (y h)) (𝓝[>] 0) (𝓝 (-8)))
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Precise m (time m l q) (stretch m l q*a) ε (time m l (s h))
      (imageRoot m l s x h) (imageRoot m l s y h) := by
  have hc : Continuous (fun v => (stretch m l v:ℂ)) := by unfold stretch; fun_prop
  have hb := (hc.tendsto q).comp hs
  filter_upwards [Metric.tendsto_nhds.mp (hb.mul hx) ε hε,
    Metric.tendsto_nhds.mp (hb.mul hy) ε hε,
    Metric.tendsto_nhds.mp (rate_limit hm hl hq hs hg) ε hε] with h h1 h2 h3
  unfold Precise
  rw [Complex.ofReal_mul]
  exact ⟨h1,h2,h3⟩

#print axioms ready
#print axioms precise
end CubicAppell.Transfer
