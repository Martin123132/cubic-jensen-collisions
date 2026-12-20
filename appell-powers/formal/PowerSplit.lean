import Operator
import PowerSimple
import NearHeat
import PowerInterval

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- One fixed disk around the extreme double location. For every tolerance
    all sufficiently close earlier and later powers have the indicated pair,
    with global simplicity and the same signed square-gap coefficient. -/
theorem power_split {m : ℕ} (hm : 0 < m) {l t : ℝ} (ht : t ≠ 0)
    (he : (power m l t).discr = 0) :
    l ≠ 0 ∧ deriv (fun u : ℂ => (power m l u).discr) (t:ℂ) ≠ 0 ∧
    ∃ A R : ℝ, 0 < R ∧ Contact m l t A ∧
      (∀ z : ℂ, dist z (A:ℂ) < R → ((power m l t).eval z = 0 ↔ z = (A:ℂ))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ |t| ∧
        (∀ u : ℝ, t-η < u → u < t → Incoming m l t A R ε u) ∧
        (∀ u : ℝ, t < u → u < t+η → Outgoing m l t A R ε u) := by
  have hl : l ≠ 0 := by
    intro h
    rw [h,Complex.ofReal_zero] at he
    exact zero_lambda hm (Complex.ofReal_ne_zero.mpr ht) he
  refine ⟨hl,power_simple hm hl ht he,?_⟩
  match m with
  | 0 => omega
  | 1 => exact False.elim (herm_discr (one_ne_zero : (1:ℂ) ≠ 0) 1 he)
  | n+2 =>
    obtain ⟨ha,hs⟩ := time_bij (n+2) l hm hl
    obtain ⟨q,rfl⟩ := hs t
    have hq : q ≠ 0 := by intro h; simp [h,time] at ht
    have hc := Complex.ofReal_ne_zero.mpr (stretch_ne hm hl hq)
    have hh := (tick_zero_iff hm hl hq).mp he
    obtain ⟨a,r,δ,b,hr,hd,hz,h1,_,hball,h0,db,hp,hg,_⟩ := Split.rightmost_split q n hh
    obtain ⟨R,hR,hevent⟩ := ready hm hl hq a hr
    refine ⟨stretch (n+2) l q*a,R,hR,transfer_contact hl hq hz h1,?_,?_⟩
    · intro z
      obtain ⟨x,rfl⟩ : ∃ x : ℂ, z = stretch (n+2) l q * x :=
        ⟨z / stretch (n+2) l q,(mul_div_cancel₀ _ hc).symm⟩
      intro hx
      rw [scaled_eval hm,mul_eq_zero,or_iff_right (pow_ne_zero _ hc),
        hball _ (fits_pull hevent.self_of_nhds.2.2.2 hx),Complex.ofReal_mul]
      exact ⟨fun e => by rw [e],mul_left_cancel₀ hc⟩
    intro ε hε
    have htop : ∀ᶠ h in 𝓝[>] (0:ℝ), Split.Top (n+2) q a r b h := by
      filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds]
        with h hpos hlt
      exact hp h hpos hlt
    exact actual_interval ha hs ht (near_heat hl hq hR hε hevent h0 db hg htop)

#check power_split
#print Contact
#print Before
#print After
#print Window
#print Precise
#print rate

#print axioms power_split
end CubicAppell.Transfer
