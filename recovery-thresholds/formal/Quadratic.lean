import RowLaws
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

theorem first_deriv (hb : Good b) (hn : 3 ≤ n) (d : ℂ) :
    HasDerivAt (fun s => measurement n (move b 2 s) 1) 1 d := by
  let t := kappa n (move b 2 d) 2
  let f := cubic n t 0
  have gf : Good f := ⟨cubic_zero _ _ _,cubic_one _ _ _⟩
  have gd := hb.shift (j:=2) le_rfl d
  have two : move b 2 d 2 = f 2 := by
    apply slot_from_log gd gf _ (by omega) (show 2 ≤ n by omega)
    · rw [show f = cubic n t 0 from rfl,logs_cubic _ _ _ (by omega)]
      simp [logs,t]
    · intro i hi
      interval_cases i
      · rw [gf.zero,gd.zero]
      · rw [gf.one,gd.one]
  simp [move] at two
  have e (x : ℂ) : measurement n (move b 2 x) 1 = measurement n (move f 2 (x-d)) 1 := by
    apply tail_independent (j:=3) (hb.shift le_rfl x) _ (by omega) (by omega)
    intro i hi
    interval_cases i
    · simp [move,hb.zero,gf.zero]
    · simp [move,hb.one,gf.one]
    · simp [move,← two]
  have h := equation_eleven t 0 hn (j:=2) le_rfl (by omega) 1 (by omega)
  have h' : HasDerivAt (fun s => measurement n (move f 2 s) 1) 1 (d-d) := by
    rw [sub_self]
    simpa [f] using h
  simp_rw [e]
  simpa only [Function.comp_def,mul_one] using
    h'.comp (h:=fun x => x-d) d ((hasDerivAt_id' d).sub_const d)

theorem first_change (hb : Good b) (hc : Good c) (hn : 3 ≤ n) :
    measurement n c 1 - measurement n b 1 = c 2 - b 2 := by
  let s := c 2 - b 2
  have e : Before 3 (move b 2 s) c := by
    intro i hi
    interval_cases i <;> simp [move,hb.zero,hc.zero,hb.one,hc.one,s]
  have he := tail_independent (hb.shift le_rfl s) e (by omega) (show 1<3 by omega) n
  have h (d : ℂ) : HasDerivAt (fun x => measurement n (move b 2 x) 1 - x) 0 d := by
    have hv := (first_deriv hb hn d).sub (hasDerivAt_id' d)
    rw [sub_self] at hv
    exact hv
  have v := flat_line h s 0
  rw [he,move_zero,sub_zero] at v
  exact sub_eq_iff_eq_add.mpr (by rw [← v];ring)

def weight (n j : ℕ) : ℂ := (-1:ℂ)^(j-1) / (2 * speed n j)

theorem weight_ne (hj : 0 < j) (hjn : j ≤ n) : weight n j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by norm_num) (speed_ne hj hjn))

theorem vertex_line (hb : Good b) (hj : 3 ≤ j) (hjn : j ≤ n) (s : ℂ) :
    measurement n (move b j s) j - weight n j * kappa n (move b j s) j ^ 2 =
    measurement n b j - weight n j * kappa n b j ^ 2 := by
  let f := fun x => measurement n (move b j x) j -
    weight n j * kappa n (move b j x) j ^ 2
  have h (d : ℂ) : HasDerivAt f 0 d := by
    have g := line_deriv hb hj hjn le_rfl d
    rw [ite_eq_left rfl,k_move hb (by omega)] at g
    have u := (((hasDerivAt_id' d).const_mul (speed n j)).const_add (kappa n b j)).pow 2
    unfold f
    simp_rw [k_move hb (by omega : 2 ≤ j)]
    have hv := g.sub (u.const_mul (weight n j))
    have nz := speed_ne (by omega : 0<j) hjn
    have e : (-1:ℂ)^(j-1) * (kappa n b j + speed n j * d) -
        weight n j * (2 * (kappa n b j + speed n j * d) * speed n j) = 0 := by
      unfold weight
      field_simp
      ring
    simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] at hv
    rw [e] at hv
    exact hv
  simpa only [f,move_zero] using flat_line h s 0

/-- Exact form of (10): the remainder is independent of all slots at and above j. -/
theorem quadratic (hb : Good b) (hc : Good c) (h : Before j b c)
    (hj : 3 ≤ j) (hjn : j ≤ n) :
    measurement n c j - measurement n b j =
      weight n j * (kappa n c j ^ 2 - kappa n b j ^ 2) := by
  let s := c j-b j
  have g := hb.shift (j:=j) (by omega) s
  have e : Before (j+1) (move b j s) c := by
    intro i hi
    by_cases he : i=j
    · subst i; simp [move,s]
    · simp [move,he,h i (by omega)]
  have a := vertex_line hb hj hjn s
  rw [tail_independent g e (by omega) (by omega),e.logs g hc n j (by omega)] at a
  linear_combination a

theorem row_square_iff (hb : Good b) (hc : Good c) (h : Before j b c)
    (hj : 3 ≤ j) (hjn : j ≤ n) :
    measurement n b j = measurement n c j ↔ kappa n b j ^ 2 = kappa n c j ^ 2 := by
  rw [eq_comm,← sub_eq_zero,quadratic hb hc h hj hjn,mul_eq_zero,
    or_iff_right (weight_ne (by omega) hjn),sub_eq_zero,eq_comm]

theorem hit_row (hb : Good b) (hj : 3 ≤ j) (hjn : j ≤ n) (y : ℂ) :
    ∃ c, Good c ∧ Before j b c ∧ measurement n c j = y := by
  have nz := weight_ne (by omega : 0<j) hjn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (kappa n b j ^ 2 + (y-measurement n b j)/weight n j) (by decide : 0<2)
  obtain ⟨c,hc,h,e⟩ := set_log hb (by omega) hjn z
  refine ⟨c,hc,h,?_⟩
  have a := quadratic hb hc h hj hjn
  rw [e,hz,add_sub_cancel_left,mul_div_cancel₀ _ nz] at a
  linear_combination a

end InverseI5
