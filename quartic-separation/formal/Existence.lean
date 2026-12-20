import Bounds

/- Martin Ollett | private formalization by OpenAI Codex.
   The sum is centered at the requested point, not necessarily at zero. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
namespace Construction

def series (a : ℂ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * (z-a)^n

variable {c d : ℕ → ℂ}

private theorem EntireCoeffs.sum_at (hc : EntireCoeffs c) (a z : ℂ) :
    Summable (fun n => c n * (z-a)^n) := by
  apply Summable.of_norm_bounded (hc (‖z-a‖+1) (by positivity))
  intro n
  rw [norm_mul, norm_pow]
  gcongr
  linarith

private theorem split (hc : EntireCoeffs c) (a z : ℂ) :
    series a c z = c 0 + ∑' n : ℕ, c (n+1) * (z-a)^(n+1) := by
  simpa only [series, pow_zero, mul_one] using (hc.sum_at a z).tsum_eq_zero_add

private theorem center (hc : EntireCoeffs c) (a : ℂ) :
    series a c a = c 0 := by simp [split hc]

theorem termwise (hc : EntireCoeffs c) (hd : EntireCoeffs d)
    (h : ∀ n, c (n+1) = d n / ↑(n+1)) (a z : ℂ) :
    HasDerivAt (series a c) (series a d z) z := by
  let R := ‖z-a‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hz : z ∈ Metric.ball a R := by
    rw [Metric.mem_ball, dist_eq_norm]
    unfold R
    linarith
  let g (n : ℕ) (y : ℂ) := c (n+1) * (y-a)^(n+1)
  let g' (n : ℕ) (y : ℂ) := d n * (y-a)^n
  have hterm (n : ℕ) (y : ℂ) : HasDerivAt (g n) (g' n y) y := by
    have aux := ((((hasDerivAt_id' y).sub_const a).pow (n+1)).const_mul (c (n+1)))
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have k : c (n+1) * (((n+1:ℕ):ℂ) * (y-a)^(n+1-1) * 1) = g' n y := by
      rw [h, mul_one, ← mul_assoc, div_mul_cancel₀ _ hn, Nat.add_sub_cancel]
    rw [← k]
    exact aux
  have hbound (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball a R) :
      ‖g' n y‖ ≤ ‖d n‖ * R^n := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    unfold g'
    rw [norm_mul, norm_pow]
    gcongr
  have hsum : Summable (fun n => g n a) := by
    simp [g]
  have hder := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=g') (hd R hR)
    Metric.isOpen_ball (convex_ball a R).isPreconnected (fun n y _ => hterm n y)
    hbound (Metric.mem_ball_self hR) hsum hz
  rw [show series a c = (fun y => c 0 + ∑' n, g n y) from funext (split hc a)]
  exact hder.const_add (c 0)

private theorem shift (hd : EntireCoeffs d)
    (h0 : d 0 = 0) (h : ∀ n, d (n+1) = c n) (a z : ℂ) :
    series a d z = series a c z * (z-a) := by
  rw [split hd, h0, zero_add]
  simp only [h, pow_succ, ← mul_assoc, tsum_mul_right, series]

end Construction

open Construction

theorem entire_pair (q a u v : ℂ) :
    ∃ f : ℂ → ℂ, Solves q f ∧ f a = u ∧ deriv f a = v := by
  let A n := (row q a u v n).1
  let B n := (row q a u v n).2.1
  let H n := (row q a u v n).2.2
  let D n := rhs q a (row q a u v n)
  obtain ⟨ha,hb,hh,hd⟩ : EntireCoeffs A ∧ EntireCoeffs B ∧ EntireCoeffs H ∧ EntireCoeffs D :=
    converges q a u v
  have p (z : ℂ) := termwise ha hb (fun n => by simp [A,B,row]) a z
  have r (z : ℂ) := termwise hb hd (fun n => by simp [B,D,row]) a z
  have hp : deriv (series a A) = series a B := funext fun z => (p z).deriv
  refine ⟨series a A, ⟨fun z => (p z).differentiableAt, ?_⟩, ?_, ?_⟩
  · intro z
    rw [hp, (r z).deriv]
    have hs : series a H z = series a A z * (z-a) :=
      shift hh (by simp [H,row]) (fun n => by simp [H,A,row]) a z
    have ht : series a D z = 8*q*series a B z - 4*a*series a A z - 4*series a H z := by
      have comb := (((hb.sum_at a z).hasSum.mul_left (8*q)).sub
        ((ha.sum_at a z).hasSum.mul_left (4*a))).sub ((hh.sum_at a z).hasSum.mul_left 4)
      have eq : (fun n => D n * (z-a)^n) =
          (fun n => 8*q*(B n * (z-a)^n) - 4*a*(A n * (z-a)^n) - 4*(H n * (z-a)^n)) := by
        funext n
        simp only [D,rhs,A,B,H,sub_mul,mul_assoc]
      unfold series
      rw [eq]
      exact comb.tsum_eq
    rw [ht, hs]
    ring
  · rw [center ha]; rfl
  · rw [hp, center hb]; rfl

/-- For the converse, the two initial values are independently attainable. -/
theorem entire_iff (q a : ℂ) (n : ℕ) :
    ((P q (n+2)).eval a = 0 ∧ (Polynomial.derivative (P q (n+2))).eval a = 0) ↔
      ∀ f : ℂ → ℂ, Solves q f → iteratedDeriv (n+2) f a = 0 := by
  constructor
  · rintro ⟨ha,hb⟩ f hf
    exact hf.contact_deriv ha hb
  · intro h
    apply (double_iff q a n).mpr
    intro u v
    obtain ⟨f, hf, hu, hv⟩ := entire_pair q a u v
    have hz := h f hf
    rw [hf.jet_eq,hu,hv] at hz
    exact hz

#print axioms entire_pair
#print axioms entire_iff
end CubicAppell
