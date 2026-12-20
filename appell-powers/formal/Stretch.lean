import PowerCensus

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

def stretch (m : ℕ) (l q : ℝ) := 8*l*q/(m:ℝ)

theorem clock_Q (m : ℕ) (l q : ℝ) (hm : 0 < m) :
    power m l (time m l q) =
      Q ((q:ℂ)*(stretch m l q:ℂ)^2) ((1/4)*(stretch m l q:ℂ)^3) m := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [time_coe,power,tick,stretch]
  push_cast
  congr 2 <;> field_simp <;> ring

theorem scaled_eval {m : ℕ} (hm : 0 < m) (l q : ℝ) (z : ℂ) :
    (power m l (time m l q)).eval (stretch m l q * z) =
      (stretch m l q:ℂ)^m * cubic q m z := by
  rw [clock_Q _ _ _ hm,Q_eval,at_quarter,cubic_as_eval]

theorem scaled_first (n : ℕ) (l q : ℝ) (z : ℂ) :
    (power (n+1) l (time (n+1) l q)).derivative.eval (stretch (n+1) l q * z) =
      (stretch (n+1) l q:ℂ)^n * deriv (cubic q (n+1)) z := by
  rw [clock_Q _ _ _ (by omega),Q_diff,eval_mul,eval_C,Q_eval,
    cubic_deriv,← at_quarter,Q_diff]
  simp only [eval_mul,eval_C]
  ring

theorem scaled_second (n : ℕ) (l q : ℝ) (z : ℂ) :
    (power (n+2) l (time (n+2) l q)).derivative.derivative.eval (stretch (n+2) l q * z) =
      (stretch (n+2) l q:ℂ)^n * deriv (deriv (cubic q (n+2))) z := by
  have hs : deriv (deriv (cubic q (n+2))) z =
      (P (q:ℂ) (n+2)).derivative.derivative.eval z := by
    rw [cubic_deriv]
    exact ((P (q:ℂ) (n+2)).derivative.hasDerivAt z).deriv
  rw [hs,clock_Q _ _ _ (by omega),← at_quarter]
  simp only [Q_diff,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,Q_eval]
  ring

theorem stretch_ne {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    stretch m l q ≠ 0 := by unfold stretch; positivity

/-- Encode both orientations in one inequality. -/
theorem opposite {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    l * time m l q * stretch m l q < 0 := by
  rw [show l * time m l q * stretch m l q =
    -(1024 * l^4 * q^4 / (m:ℝ)^2) by unfold time stretch; ring]
  exact neg_neg_of_pos (by positivity)

#print axioms clock_Q
#print axioms scaled_eval
#print axioms scaled_first
#print axioms scaled_second
#print axioms stretch_ne
#print axioms opposite
end CubicAppell.Transfer
