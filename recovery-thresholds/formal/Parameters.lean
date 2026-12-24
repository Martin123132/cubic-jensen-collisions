import Gaussian
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

theorem star_good (n : ℕ) (t a : ℂ) : Good (cubic n t a) :=
  ⟨cubic_zero _ _ _,cubic_one _ _ _⟩

theorem slots_fixed (t a : ℂ) (hn : 3 ≤ n) : Before 3 (cubic n t 0) (cubic n t a) := by
  intro j hj
  have l := star_good n t 0
  have u := star_good n t a
  have low : Before 2 (cubic n t 0) (cubic n t a) := by
    intro i hi
    interval_cases i
    · rw [l.zero,u.zero]
    · rw [l.one,u.one]
  rcases (show j < 2 ∨ j = 2 by omega) with h|h
  · exact low j h
  · subst j
    have le : 2 ≤ n := by omega
    apply slot_from_log l u low (by omega) le
    rw [logs_cubic _ _ _ le,logs_cubic _ _ _ le]
    simp [logs]

theorem first_row (hb : Good b) (hn : 3 ≤ n) :
    measurement n b 1 = b 2 := by
  have h : 2 ≤ n := by omega
  have z : cubic n 0 0 2 = 0 := by
    have e := slot_two (star_good n 0 0) n
    rw [logs_cubic _ _ _ h,show logs 0 0 2=0 by simp [logs]] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (speed_ne (by omega) h)
  have e := first_change (star_good n 0 0) hb hn
  rw [z,pure_row _ (by omega) (Nat.choose_pos h)] at e
  simpa using e

theorem star_first (hn : 3 ≤ n) (t a : ℂ) :
    measurement n (cubic n t a) 1 = (n.choose 2:ℂ) * t := by
  rw [← tail_independent (star_good n t 0) (slots_fixed t a hn) le_rfl (by omega),
      pure_row _ (by omega) (Nat.choose_pos (by omega : 2 ≤ n)),Nat.choose_one_right,pow_one]

theorem third_weight (hn : 3 ≤ n) : weight n 3 = (n.choose 3:ℂ) := by
  have h : (n.choose 3:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [weight,speed,Nat.descFactorial_eq_factorial_mul_choose]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem star_third (hn : 3 ≤ n) (t a : ℂ) :
    measurement n (cubic n t a) 3 =
      ((n.choose 2).choose 3:ℂ) * t^3 + (n.choose 3:ℂ) * a^2 := by
  have he := quadratic (star_good n t 0) (star_good n t a) (slots_fixed t a hn) le_rfl hn
  have le : 3 ≤ n.choose 2 := (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 hn)
  rw [pure_row _ (by omega) le,third_weight hn,logs_cubic _ _ _ hn,
    logs_cubic _ _ _ hn,show logs t a 3=a by simp [logs],show logs t 0 3=0 by simp [logs],
    zero_pow (by decide : 2≠0),sub_zero] at he
  linear_combination he

def readShift (n : ℕ) (u : ℂ) : ℂ := u / (n.choose 2:ℂ)
def readSquare (n : ℕ) (u v : ℂ) : ℂ :=
  (v - ((n.choose 2).choose 3:ℂ) * (readShift n u)^3) / (n.choose 3:ℂ)

theorem parameters (hn : 3 ≤ n) (t a : ℂ) :
    let c := measurement n (raw (star n t a))
    readShift n (c 1) = t ∧ readSquare n (c 1) (c 3) = a^2 := by
  have u : (n.choose 2:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n)).ne'
  have v : (n.choose 3:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  dsimp only [readSquare,readShift]
  rw [raw_star hn,star_first hn,star_third hn,mul_div_cancel_left₀ _ u,
      add_sub_cancel_left,mul_div_cancel_left₀ _ v]
  exact ⟨rfl,rfl⟩

theorem distinct_signs (hn : 3 ≤ n) (t a : ℂ) :
    star n t a = star n t (-a) ↔ a=0 := by
  refine ⟨fun e => ?_, fun h => by simp [h]⟩
  have h := congrArg (fun v => kappa n (raw v) 3) e
  rw [raw_star hn,raw_star hn,logs_cubic _ _ _ hn,logs_cubic _ _ _ hn] at h
  simp [logs] at h
  linear_combination h / 2

/-- The two extracted values are candidates only. Comparing the predicted
    reduced record gives an exact model-membership test for either square root. -/
theorem model_test (hn : 3 ≤ n) (v : Vec (n-1)) (t a : ℂ)
    (ht : readShift n (measurement n (raw v) 1) = t)
    (ha : readSquare n (measurement n (raw v) 1) (measurement n (raw v) 3) = a^2) :
    sparseRecord n (star n t a) = sparseRecord n v ↔ ∃ u y, v = star n u y := by
  rw [exact_fibre hn]
  constructor
  · rintro (e|e)
    · exact ⟨t,a,e⟩
    · exact ⟨t,-a,e⟩
  · rintro ⟨u,y,rfl⟩
    obtain ⟨h₁,h₃⟩ := parameters hn u y
    have et := h₁.symm.trans ht
    have ea := h₃.symm.trans ha
    rw [et]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ea with e|e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e])

theorem second_row (hb : Good b) (hn : 3 ≤ n) :
    measurement n b 2 =
      ((n.choose 2).choose 2:ℂ) * (readShift n (measurement n b 1))^2 := by
  let t := readShift n (measurement n b 1)
  have u : (n.choose 2:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n)).ne'
  have eq : measurement n (cubic n t 0) 1 = measurement n b 1 := by
    rw [star_first hn]
    exact mul_div_cancel₀ _ u
  have g := star_good n t 0
  have low : Before 3 b (cubic n t 0) := by
    intro i hi
    interval_cases i
    · rw [hb.zero,g.zero]
    · rw [hb.one,g.one]
    · rw [← first_row hb hn,← first_row g hn,eq]
  have le : 2 ≤ n.choose 2 := (show 2 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 hn)
  rw [tail_independent hb low le_rfl (by omega),pure_row _ (by omega) le]

end InverseI5
