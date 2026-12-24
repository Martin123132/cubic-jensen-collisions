import Threshold
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

/-- Ordinary centred monic coefficients. Only slots 0 through n are read. -/
structure Good (b : ℕ → ℂ) : Prop where
  zero : b 0 = 1
  one : b 1 = 0

def Before (j : ℕ) (b c : ℕ → ℂ) := ∀ i, i < j → b i = c i
def mirror (b : ℕ → ℂ) (i : ℕ) := (-1:ℂ)^i * b i
def speed (n j : ℕ) : ℂ := (j:ℂ) / n.descFactorial j

theorem speed_ne (hj : 0 < j) (hjn : j ≤ n) : speed n j ≠ 0 :=
  div_ne_zero (by exact_mod_cast hj.ne')
    (by exact_mod_cast (Nat.descFactorial_pos.mpr hjn).ne')

theorem Good.mir (hb : Good b) : Good (mirror b) :=
  ⟨by simp [mirror,hb.zero], by simp [mirror,hb.one]⟩

theorem Good.shift (hb : Good b) (hj : 2 ≤ j) (s : ℂ) : Good (move b j s) :=
  ⟨by simp [move,hb.zero,show 0 ≠ j by omega], by simp [move,hb.one,show 1 ≠ j by omega]⟩

theorem Before.reverse (h : Before j b c) : Before j c b := fun i hi => (h i hi).symm

theorem before_move (b : ℕ → ℂ) (j : ℕ) (s : ℂ) : Before j b (move b j s) := by
  intro i hi
  simp [move, hi.ne]

theorem k_zero (hb : Good b) (n : ℕ) : kappa n b 0 = 0 := by
  simpa [beta,hb.zero] using log_convolution hb.zero n 0

theorem k_one (hb : Good b) (n : ℕ) : kappa n b 1 = 0 := by
  simpa [sum_range_succ,beta,hb.zero,hb.one,k_zero hb] using log_convolution hb.zero n 1

theorem log_front (hb : Good b) (n j : ℕ) :
    (∑ i ∈ range j, kappa n b i * beta n b (j-i)) + kappa n b j =
      speed n j * b j := by
  have h := log_convolution hb.zero n j
  rw [sum_range_succ,Nat.sub_self,show beta n b 0 = 1 by simp [beta,hb.zero],mul_one] at h
  rw [h,speed,beta]
  ring

/-- Triangular increment, with all later coefficients unrestricted. -/
theorem log_delta (hb : Good b) (hc : Good c) (h : Before j b c) (n : ℕ) :
    kappa n c j = kappa n b j + speed n j * (c j - b j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e : (∑ i ∈ range j, kappa n b i * beta n b (j-i)) =
        ∑ i ∈ range j, kappa n c i * beta n c (j-i) := by
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      by_cases z : i=0
      · simp [z,k_zero hb,k_zero hc]
      rw [ih i lt (fun v hv => h v (by omega)),h i lt,sub_self,mul_zero,add_zero,
        beta,beta,h (j-i) (by omega)]
    have g := log_front hb n j
    rw [e] at g
    linear_combination log_front hc n j - g

theorem Before.logs (h : Before j b c) (hb : Good b) (hc : Good c) (n : ℕ) :
    Before j (kappa n b) (kappa n c) := by
  intro i hi
  rw [log_delta hb hc (j:=i) (fun v hv => h v (by omega)) n,h i hi,sub_self,mul_zero,add_zero]

theorem k_move (hb : Good b) (hj : 2 ≤ j) (n : ℕ) (s : ℂ) :
    kappa n (move b j s) j = kappa n b j + speed n j*s := by
  rw [log_delta hb (hb.shift hj s) (before_move b j s) n]
  simp [move]

theorem k_mirror (hb : Good b) (n j : ℕ) :
    kappa n (mirror b) j = (-1:ℂ)^j * kappa n b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h := log_front hb.mir n j
    have e : (∑ i ∈ range j, kappa n (mirror b) i * beta n (mirror b) (j-i)) =
        (-1:ℂ)^j * ∑ i ∈ range j, kappa n b i * beta n b (j-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      have u : (-1:ℂ)^i * (-1)^(j-i) = (-1:ℂ)^j := by rw [← pow_add,Nat.add_sub_of_le lt.le]
      rw [ih i lt,beta,beta,mirror]
      linear_combination kappa n b i * (b (j-i) / (n.descFactorial (j-i):ℂ)) * u
    rw [e,mirror] at h
    linear_combination h - (-1:ℂ)^j * log_front hb n j

theorem slot_from_log (hb : Good b) (hc : Good c) (h : Before j b c)
    (hj : 0 < j) (hjn : j ≤ n) (e : kappa n b j = kappa n c j) : b j = c j := by
  have g := log_delta hb hc h n
  rw [← e] at g
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -g :
    speed n j * (c j-b j) = 0)).resolve_left (speed_ne hj hjn))).symm

theorem slot_two (hb : Good b) (n : ℕ) : kappa n b 2 = speed n 2 * b 2 := by
  simpa [sum_range_succ,k_zero hb,k_one hb] using log_front hb n 2

theorem set_log (hb : Good b) (hj : 2 ≤ j) (hjn : j ≤ n) (x : ℂ) :
    ∃ c, Good c ∧ Before j b c ∧ kappa n c j = x := by
  let s := (x-kappa n b j)/speed n j
  refine ⟨move b j s,hb.shift hj s,before_move b j s,?_⟩
  rw [k_move hb hj]; unfold s
  rw [mul_div_cancel₀ _ (speed_ne (by omega) hjn)]
  ring

end InverseI5
