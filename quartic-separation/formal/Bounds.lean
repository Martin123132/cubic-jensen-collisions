import Jets
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/- Martin Ollett | private construction of entire solutions by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Construction

abbrev Row := ℂ × ℂ × ℂ
def rhs (q a : ℂ) (r : Row) : ℂ := 8*q*r.2.1 - 4*a*r.1 - 4*r.2.2

/-- The n-th coefficients at a of f, f', (z-a)f. -/
def row (q a u v : ℂ) : ℕ → Row
  | 0 => (u, v, 0)
  | n+1 =>
    let r := row q a u v n
    (r.2.1 / ↑(n+1), rhs q a r / ↑(n+1), r.1)

def major (q a : ℂ) (T : ℝ) : ℝ := ‖8*q‖ + ‖4*a‖ + ‖(4:ℂ)‖*T

def Bounded (r : Row) (n : ℕ) (T M : ℝ) : Prop :=
  ‖r.1‖ * T^n ≤ M ∧ ‖r.2.1‖ * T^n ≤ M ∧ ‖r.2.2‖ * T^n ≤ M*T

private theorem rhs_bound {r : Row} {n : ℕ} {T M : ℝ} (q a : ℂ)
    (ht : 0 ≤ T) (h : Bounded r n T M) :
    ‖rhs q a r‖ * T^n ≤ M * major q a T := by
  obtain ⟨hu,hv,hw⟩ := h
  calc
    _ ≤ (‖8*q*r.2.1 - 4*a*r.1‖ + ‖4*r.2.2‖) * T^n :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg ht n)
    _ ≤ (‖8*q*r.2.1‖ + ‖4*a*r.1‖ + ‖4*r.2.2‖) * T^n :=
      mul_le_mul_of_nonneg_right (add_le_add_left (norm_sub_le _ _) _) (pow_nonneg ht n)
    _ = ‖8*q‖ * (‖r.2.1‖*T^n) + ‖4*a‖ * (‖r.1‖*T^n) +
        ‖(4:ℂ)‖ * (‖r.2.2‖*T^n) := by simp only [norm_mul]; ring
    _ ≤ ‖8*q‖ * M + ‖4*a‖ * M + ‖(4:ℂ)‖ * (M*T) := by gcongr
    _ = M * major q a T := by unfold major; ring

private theorem divide_step (x : ℂ) (n : ℕ) {T M D : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M) (hx : ‖x‖*T^n ≤ M*D) (hn : D*T ≤ ↑(n+1)) :
    ‖x / ↑(n+1)‖ * T^(n+1) ≤ M := by
  rw [norm_div, Complex.norm_natCast, pow_succ, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = ‖x‖ * T^n * T := by ring
    _ ≤ M*D*T := mul_le_mul_of_nonneg_right hx ht
    _ ≤ M*↑(n+1) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hm

private theorem scaled (q a u v : ℂ) (T : ℝ) (ht : 1 ≤ T) :
    ∃ N : ℕ, ∃ M : ℝ, ∀ n ≥ N, Bounded (row q a u v n) n T M := by
  have ht0 : 0 ≤ T := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max T (major q a T * T))
  let r := row q a u v N
  let M := (‖r.1‖ + ‖r.2.1‖ + ‖r.2.2‖)*T^N
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨N,M,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    change Bounded r N T M
    refine ⟨?_,?_,le_trans ?_ (le_mul_of_one_le_right hm ht)⟩ <;>
      unfold M <;> apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht0 N) <;>
      linarith [norm_nonneg r.1, norm_nonneg r.2.1, norm_nonneg r.2.2]
  | succ n hn ih =>
    have hn' : max T (major q a T*T) ≤ ((n+1:ℕ):ℝ) :=
      le_trans hN.le (by exact_mod_cast Nat.le_succ_of_le hn)
    obtain ⟨hu,hv⟩ := max_le_iff.mp hn'
    rw [row]
    refine ⟨divide_step _ n ht0 hm (D:=1) ?_ ?_,
      divide_step _ n ht0 hm (rhs_bound q a ht0 ih) hv, ?_⟩
    · simpa using ih.2.1
    · simpa using hu
    · rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih.1 ht0

def EntireCoeffs (c : ℕ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → Summable (fun n => ‖c n‖ * R^n)

private theorem geometric {c : ℕ → ℂ} {T R M : ℝ} {N : ℕ} (hr : 0 < R)
    (ht : 2*R ≤ T) (h : ∀ n ≥ N, ‖c n‖ * T^n ≤ M) :
    Summable (fun n => ‖c n‖ * R^n) := by
  have ht0 : 0 < T := by linarith
  have hg := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
  apply Summable.of_norm_bounded_eventually hg
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖c n‖ * (T*(1/2))^n := by gcongr; linarith
    _ = ‖c n‖ * T^n * (1/2:ℝ)^n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h n hn) (by positivity)

theorem converges (q a u v : ℂ) :
    EntireCoeffs (fun n => (row q a u v n).1) ∧
    EntireCoeffs (fun n => (row q a u v n).2.1) ∧
    EntireCoeffs (fun n => (row q a u v n).2.2) ∧
    EntireCoeffs (fun n => rhs q a (row q a u v n)) := by
  have all (R : ℝ) (hr : 0 < R) := scaled q a u v (max (2*R) 1) (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro R hr <;> obtain ⟨N,M,h⟩ := all R hr
  · exact geometric (N:=N) (M:=M) hr (le_max_left _ 1) fun n hn => (h n hn).1
  · exact geometric (N:=N) (M:=M) hr (le_max_left _ 1) fun n hn => (h n hn).2.1
  · exact geometric (N:=N) (M:=M*max (2*R) 1) hr (le_max_left _ 1) fun n hn => (h n hn).2.2
  · exact geometric (N:=N) (M:=M*major q a (max (2*R) 1)) hr (le_max_left _ 1)
      fun n hn => rhs_bound q a (by positivity) (h n hn)

#print axioms converges
end CubicAppell.Construction
