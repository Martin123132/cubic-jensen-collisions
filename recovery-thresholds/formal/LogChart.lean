import MovingCentre
import Rank
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

variable {n i m : ℕ}

/-- Ordinary generating coefficients for the inverse Euler logarithm.
    k 0 is unused. -/
def ecs (k : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | d+1 => (∑ j : Fin (d+1), k (d+1-j.val) * ecs k j.val) / (d+1:ℕ)
termination_by d => d

def fromLog (n : ℕ) (k : ℕ → ℂ) (d : ℕ) :=
  (n.descFactorial d : ℂ) * ecs k d

theorem ecs_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : E → ℕ → ℂ) (hk : ∀ d, ContDiff ℂ 1 (fun y => k y d)) (d : ℕ) :
    ContDiff ℂ 1 (fun y => ecs (k y) d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp only [ecs]; exact contDiff_const
    | succ d =>
      simp only [ecs]
      apply ContDiff.div_const
      apply ContDiff.sum
      intro j _
      exact (hk _).mul (ih _ j.isLt)

theorem fromLog_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : E → ℕ → ℂ) (hk : ∀ d, ContDiff ℂ 1 (fun y => k y d)) (n d : ℕ) :
    ContDiff ℂ 1 (fun y => fromLog n (k y) d) :=
  contDiff_const.mul (ecs_smooth k hk d)

theorem fl0 (n : ℕ) (k : ℕ → ℂ) : fromLog n k 0 = 1 := by simp [fromLog,ecs]
theorem fl1 (n : ℕ) {k : ℕ → ℂ} (h : k 1 = 0) : fromLog n k 1 = 0 := by
  simp [fromLog,ecs,h]

theorem fl_beta (k : ℕ → ℂ) (hi : i ≤ n) : beta n (fromLog n k) i = ecs k i := by
  have h : (n.descFactorial i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hi).ne'
  exact mul_div_cancel_left₀ _ h

theorem ecs_sum {k : ℕ → ℂ} (h0 : k 0 = 0) (i : ℕ) :
    (∑ j ∈ range (i+1), k j * ecs k (i-j)) = (i:ℂ)*ecs k i := by
  rw [← sum_range_reflect]
  have h : (∑ j ∈ range (i+1), k (i+1-1-j) * ecs k (i-(i+1-1-j))) =
      ∑ j ∈ range (i+1), k (i-j) * ecs k j := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [h,sum_range_succ,Nat.sub_self,h0,zero_mul,add_zero]
  cases i with
  | zero => simp
  | succ d =>
    rw [ecs, Fin.sum_univ_eq_sum_range (fun j => k (d+1-j)*ecs k j)]
    exact (mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero d : (↑(d+1:ℕ) : ℂ) ≠ 0)).symm

theorem log_right {k : ℕ → ℂ} (h0 : k 0 = 0) (hi : i ≤ n) :
    kappa n (fromLog n k) i = k i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := log_convolution (fl0 n k) n i
    rw [fl_beta _ hi,← ecs_sum h0, sum_range_succ,sum_range_succ,Nat.sub_self,
      fl_beta _ (Nat.zero_le n),ecs,mul_one,mul_one] at e
    refine add_left_cancel (a := ∑ j ∈ range i, k j * ecs k (i-j)) ?_
    rw [← e]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hi),fl_beta _ (by omega)]


open InverseI2 (Vec)
def logs (t a : ℂ) (j : ℕ) := if j=2 then t else if j=3 then a else 0
def vary (t a : ℂ) (i : ℕ) (s : ℂ) := move (logs t a) i s

def coords (t a : ℂ) (y : Vec m) (j : ℕ) : ℂ :=
  logs t a j + ∑ l : Fin m, if j=m+3-l.val then y l else 0

def centre (t a : ℂ) (y : Vec m) := fromLog (m+3) (coords t a y)

theorem coords_low (t a : ℂ) (y : Vec m) (j : ℕ) (hj : j ≤ 3) :
    coords t a y j = logs t a j := by
  rw [coords,sum_eq_zero,add_zero]
  intro l _
  rw [ite_eq_right (by omega)]

theorem coord_smooth (t a : ℂ) (m j : ℕ) :
    ContDiff ℂ 1 (fun y : Vec m => coords t a y j) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro l _
  by_cases e : j=m+3-l.val
  · simp only [e,ite_true]
    exact contDiff_apply ℂ ℂ l
  · simp only [ite_eq_right e]
    exact contDiff_const

theorem coords_axis (t a : ℂ) (j : Fin m) (s : ℂ) :
    coords t a (s • Pi.single j (1:ℂ)) = vary t a (m+3-j.val) s := by
  funext v
  rw [coords,sum_eq_single j]
  · simp [vary,move]
  · intro l _ hn
    simp [Pi.single_eq_of_ne hn]
  · simp


theorem logs_cubic (t a : ℂ) (j : ℕ) (hj : j ≤ n) :
    kappa n (cubic n t a) j = logs t a j := by
  rw [cubic_kappa _ _ _ hj,symbol,map_add,PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul_X_pow,logs]
  split_ifs <;> first | (exfalso;omega) | simp

theorem from_cubic (n : ℕ) (t a : ℂ) :
    fromLog n (logs t a) = cubic n t a := by
  have he (i : ℕ) (hi : i ≤ n) : ecs (logs t a) i = beta n (cubic n t a) i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => simp [ecs,beta,cubic_zero]
      | succ j =>
        apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j : ((j+1:ℕ):ℂ) ≠ 0)
        rw [← ecs_sum (by simp [logs] : logs t a 0 = 0),← log_convolution (cubic_zero n t a)]
        apply sum_congr rfl
        intro v hv
        rw [logs_cubic _ _ v (by have := mem_range.mp hv;omega)]
        by_cases h : v=0
        · simp [h,logs]
        · rw [ih _ (by omega) (by omega)]
  funext j
  by_cases hj : j ≤ n
  · rw [fromLog,he j hj,beta_cubic _ _ hj,cubic]
  · simp [fromLog,cubic,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < j)]


section
open PowerSeries InverseI2

/-- Weight with one marked i-step. The spatial sign is included. -/
def markedEdge (a : ℂ) (i m d : ℕ) :=
  (m:ℂ) * (-1:ℂ)^(m+i-1) * a^d * coeff d (marked (m+i-2))

theorem marked_power (b : ℕ) :
    InverseI3.cat^(b+1) = marked (b+1) - 2 * X * marked (b+2) := by
  have shift : marked (b+2) = InverseI2.cat * marked (b+1) := by
    unfold marked
    rw [pow_succ]
    ring
  rw [shift,show InverseI3.cat = InverseI2.cat from rfl,← marked_eq]
  unfold den
  ring

theorem edge_mark (a : ℂ) (i m d : ℕ) (hi : 4 ≤ i) :
    markedEdge a i (m+1) d = -markedEdge a i m d -
    (if d=0 then 0 else a*markedEdge a i (m+2) (d-1)) - edge a (m+i-1) d := by
  let b := m+i-2
  have e1 : m+i-1 = b+1 := by unfold b;omega
  have e2 : m+1+i-1 = b+2 := by unfold b;omega
  have e3 : m+2+i-1 = b+3 := by unfold b;omega
  have A := marked_power b
  rw [mul_assoc] at A
  unfold markedEdge edge
  rw [e1,e2,e3,show m+1+i-2=b+1 by unfold b;omega,show m+2+i-2=b+2 by unfold b;omega,
    A,map_sub,two_mul,map_add,show m+i-2=b from rfl]
  have h := congrArg (coeff d) (marked_step b)
  rw [map_add] at h
  cases d with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,add_zero] at h ⊢
    rw [h]
    simp only [ite_true, Nat.cast_succ,pow_succ]
    ring
  | succ d =>
    rw [coeff_succ_X_mul] at h
    rw [h,coeff_succ_X_mul,ite_eq_right (Nat.succ_ne_zero d),Nat.succ_sub_one]
    push_cast
    simp only [pow_succ]
    ring
end

end InverseI4
