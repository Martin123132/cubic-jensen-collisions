import ForwardLaw

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

variable {n : ℕ}

def seed (n : ℕ) (b c : ℂ) : ℂ[X] := X^n + (C b * X + C c)
def origin (n : ℕ) := heat (-1) (X^n : ℂ[X])
def perturb (n : ℕ) (w : Plane) := origin n + (C w.1 * X + C w.2)
def coord (n : ℕ) (b c : ℂ) (h : ℝ) : Plane :=
  ((h:ℂ)^(n-1)*b, (h:ℂ)^n*c)
def input (n : ℕ) (b c : ℂ) (h : ℝ) := perturb n (coord n b c h)

theorem low (b c : ℂ) : (C b * X + C c).natDegree ≤ 1 := by
  exact natDegree_add_le _ _ |>.trans (max_le
    ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)) (by simp))

theorem seed_shape (hn : 2 ≤ n) (b c : ℂ) :
    (seed n b c).Monic ∧ (seed n b c).natDegree = n := by
  have h : (C b * X + C c).natDegree < (X^n : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]; exact (low b c).trans_lt hn
  unfold seed
  exact ⟨by rw [Monic,leadingCoeff_add_of_degree_lt' (degree_lt_degree h)]
            exact (monic_X_pow n).leadingCoeff,
    (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow _)⟩

theorem perturb_heat (hn : 2 ≤ n) (w : Plane) :
    perturb n w = heat (-1) (seed n w.1 w.2) := by
  let L := C w.1 * X + C w.2
  have lin : series n (-1) L = L := by
    unfold series
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [multiplier]
    intro i _ ni
    have h : L.natDegree < 2*i := (low _ _).trans_lt (by omega)
    rw [iterate_derivative_eq_zero h,mul_zero]
  unfold perturb origin heat
  rw [(seed_shape hn _ _).2,natDegree_X_pow]
  change series n (-1) (X^n) + L = series n (-1) (X^n+L)
  conv_lhs => rhs; rw [← lin]
  have ad (k : ℕ) : derivative^[k] (X^n + L) = derivative^[k] (X^n) + derivative^[k] L := by
    induction k with
    | zero => rfl
    | succ k h => simp only [Function.iterate_succ_apply',h,map_add]
  simp only [series,ad,mul_add,Finset.sum_add_distrib]

theorem pert_shape (hn : 2 ≤ n) (w : Plane) :
    (perturb n w).Monic ∧ (perturb n w).natDegree = n := by
  rw [perturb_heat hn]
  obtain ⟨m,d⟩ := seed_shape hn w.1 w.2
  exact ⟨heat_monic (by omega) m _,(degree_heat _ (by omega)).trans d⟩

theorem origin_monic (hn : 2 ≤ n) : (origin n).Monic :=
  heat_monic (by rw [natDegree_X_pow]; omega) (monic_X_pow _) _

theorem origin_degree (hn : 2 ≤ n) : (origin n).natDegree = n := by
  rw [origin,degree_heat _ (by rw [natDegree_X_pow]; omega),natDegree_X_pow]

theorem input_scale (hn : 2 ≤ n) (b c : ℂ) {h : ℝ} (hh : 0 < h) :
    input n b c h = heat (-1) ((seed n b c).scaleRoots (h:ℂ)) := by
  rw [input,perturb_heat hn]
  congr 1
  apply Polynomial.funext
  intro z
  have ne : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨y,rfl⟩ : ∃ y : ℂ, z = h*y := ⟨z/h,(mul_div_cancel₀ _ ne).symm⟩
  rw [scaleRoots_eval_mul,(seed_shape hn _ _).2]
  simp only [seed,coord,eval_add,eval_pow,eval_X,eval_mul,eval_C,mul_pow]
  have he : (h:ℂ)^(n-1) * h = h^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  linear_combination b*y*he

end Sharp
