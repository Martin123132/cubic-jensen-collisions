import PowerBoth

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

theorem near_heat {n : ℕ} {l q a r R ε : ℝ} {b : ℂ → ℂ}
    (hl : l ≠ 0) (hq : q ≠ 0) (hR : 0 < R) (hε : 0 < ε)
    (hr : ∀ᶠ s in 𝓝 q, Ready (n+1) l (time (n+1) l q) a r (stretch (n+1) l q*a) R s)
    (h0 : b 0 = (a:ℂ)) (hb : HasDerivAt b 1 0) (hg : Split.Rates b)
    (ht : ∀ᶠ h in 𝓝[>] (0:ℝ), Split.Top (n+1) q a r b h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      Incoming (n+1) l (time (n+1) l q) (stretch (n+1) l q*a) R ε (time (n+1) l (q+h)) ∧
      Outgoing (n+1) l (time (n+1) l q) (stretch (n+1) l q*a) R ε (time (n+1) l (q-h)) := by
  have hn : 0 < n+1 := by omega
  have hlim : Tendsto b (𝓝 0) (𝓝 (a:ℂ)) := by rw [← h0]; exact hb.continuousAt.tendsto
  have hs := Split.real_step.mono_right nhdsWithin_le_nhds
  have hi := Split.imag_step.mono_right nhdsWithin_le_nhds
  have hr' : Tendsto (fun h => -Split.step h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hs.neg
  have hi' : Tendsto (fun h => -(Split.step h * Complex.I)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hi.neg
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun h => q-h) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := q)).sub hid
  have hadd : Tendsto (fun h => q+h) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := q)).add hid
  have hout := precise hn hl hq hsub (hlim.comp hs) (hlim.comp hr') (by
    simp only [rate,Function.comp_apply,Complex.ofReal_sub,show ∀ h : ℂ, (q:ℂ)-h-q = -h from fun h => by ring,
      div_neg_eq_neg_div]
    simpa only [neg_neg] using hg.1.neg) (lt_min hε hR)
  have hin := precise hn hl hq hadd (hlim.comp hi) (hlim.comp hi') (by
    simp only [rate,Function.comp_apply,Complex.ofReal_add,add_sub_cancel_left]
    exact hg.2) (lt_min hε hR)
  filter_upwards [ht,hin,hout,hadd.eventually hr,hsub.eventually hr]
    with h htop hp hm rp rm
  obtain ⟨⟨hw1,real,hw2,off⟩,hd,low,high⟩ := htop
  exact ⟨incoming rp hw2 off high hp,outgoing rm hw1 real hd low hm⟩

#print axioms near_heat
end CubicAppell.Transfer
