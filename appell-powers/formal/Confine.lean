import Scale

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

variable {c d : ℝ → ℝ}

theorem confine (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 q, ∀ x, val (c t) (d t) m x = 0 → x ∈ Set.Icc (-R) R := by
  have h : Continuous (fun p : ℝ × ℝ => val (c p.1 * p.2^2) (d p.1 * p.2^3) m 1) :=
    val_cont (by fun_prop) (by fun_prop) continuous_const _
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (q,0), val (c p.1 * p.2^2) (d p.1 * p.2^3) m 1 ≠ 0 :=
    h.continuousAt.eventually_ne (by simp)
  obtain ⟨A,hA,B,hB,hi⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨ε⁻¹,?_⟩
  filter_upwards [hA] with t ht
  intro x hx
  change -ε⁻¹ ≤ x ∧ x ≤ ε⁻¹
  rw [← abs_le]
  by_contra! hbig
  have hpos := (inv_pos.mpr hε).trans hbig
  have hsmall : x⁻¹ ∈ B := by
    apply he'
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_inv]
    exact (inv_lt_comm₀ hpos hε).mpr hbig
  have hne : x ≠ 0 := abs_pos.mp hpos
  have hn : val (c t * (x⁻¹)^2) (d t * (x⁻¹)^3) m 1 ≠ 0 :=
    hi (show (t,x⁻¹) ∈ A ×ˢ B from ⟨ht,hsmall⟩)
  apply hn
  have hs := scale (c t) (d t) (x⁻¹) x m
  rwa [inv_mul_cancel₀ hne,hx,mul_zero] at hs

theorem cover (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    {D U : Set ℝ} (hD : IsClosed D) (hU : IsOpen U)
    (h : ∀ x ∈ D, val (c q) (d q) m x = 0 → x ∈ U) :
    ∀ᶠ t in 𝓝 q, ∀ x ∈ D, val (c t) (d t) m x = 0 → x ∈ U := by
  obtain ⟨R,hR⟩ := confine hc hd m q
  have hK := (isCompact_Icc (a := -R) (b := R)).inter_right (hD.inter hU.isClosed_compl)
  have hcont : Continuous (fun p : ℝ × ℝ => val (c p.1) (d p.1) m p.2) :=
    val_cont (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd m
  have he := hK.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun t x => val (c t) (d t) m x ≠ 0)
    (fun x hx => hcont.continuousAt.eventually_ne (fun hz => hx.2.2 (h x hx.2.1 hz)))
  filter_upwards [hR,he] with t hr ht
  intro x hx hz
  by_contra hn
  exact ht x ⟨hr x hz,hx,hn⟩ hz

theorem deriv_cont (hc : Continuous c) (hd : Continuous d) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => (W (c p.1) (d p.1) m).derivative.eval p.2) := by
  cases m with
  | zero => simp [W,continuous_const]
  | succ n =>
    simp only [W_diff,eval_mul,eval_C]
    exact continuous_const.mul (val_cont (hc.comp continuous_fst) (hd.comp continuous_fst)
      continuous_snd n)

#print axioms confine
#print axioms cover
end CubicAppell.Census
