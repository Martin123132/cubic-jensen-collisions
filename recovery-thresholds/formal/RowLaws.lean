import Coordinates
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

open Polynomial

def flip : R →+* R := PowerSeries.rescale (-1:ℂ)

theorem flip_c (x : ℂ) : flip (hC x) = hC x := by
  ext k
  simp only [flip,PowerSeries.coeff_rescale,hC,PowerSeries.coeff_C]
  split <;> simp_all

theorem heat_fixed (j : ℕ) : (heat j).map flip = heat j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [heat]
  | one => simp [heat]
  | more i h₀ h₁ => simp [heat,h₀,h₁]

theorem family_mirror (n : ℕ) (b : ℕ → ℂ) :
    family n (mirror b) = (family n b).map flip := by
  have h (j : ℕ) : flip (wt b j) = wt (mirror b) j := by
    rw [wt,wt,map_mul,flip_c,map_pow,show flip H = -H from PowerSeries.rescale_neg_one_X,
      mirror,map_mul,map_pow,map_neg,map_one,neg_eq_neg_one_mul H,mul_pow]
    ring
  simp [family,Polynomial.map_sum,h,heat_fixed]

theorem mirror_record (hb : Good b) (hn : 0 < n) (r : ℕ) :
    record n (mirror b) r = record n b r := by
  obtain ⟨hm,hd,_⟩ := family_shape hb.zero hn
  rw [record,record,denominator hb.mir.zero hn,denominator hb.zero hn,
    family_mirror,map_disc _ hm (by omega),flip,PowerSeries.coeff_rescale,
    pow_mul,neg_one_sq,one_pow,one_mul]

theorem mirror_row (hb : Good b) (hn : 3 ≤ n) (hr : r ≤ n) :
    measurement n (mirror b) r = measurement n b r := by
  have bound : r ≤ n*(n-1)/2 := by
    have h : n*2 ≤ n*(n-1) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [← bridge hb.mir.zero (by omega) r bound,← bridge hb.zero (by omega) r bound,
    mirror_record hb (by omega)]

theorem row_congr (h : Before (n+1) b c) (r : ℕ) :
    measurement n b r = measurement n c r := by
  have g : time n b = time n c := by
    unfold time
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi)]
  rw [measurement,measurement,g]

theorem flat_line {f : ℂ → ℂ} (h : ∀ x, HasDerivAt f 0 x) (x y : ℂ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt) (fun z => (h z).deriv) x y

theorem move_zero (b : ℕ → ℂ) (i : ℕ) : move b i 0 = b := by funext j; simp [move]

theorem line_deriv (hb : Good b) (hj : 3 ≤ j) (hjn : j ≤ n) (hr : r ≤ j) (d : ℂ) :
    HasDerivAt (fun x => measurement n (move b j x) r)
      (if r=j then (-1:ℂ)^(j-1)*kappa n (move b j d) j else 0) d := by
  have g := hb.shift (j:=j) (by omega) d
  have h := equation_nine g.zero g.one hj hjn r hr
  have e (s : ℂ) : move (move b j d) j (s-d) = move b j s := by
    ext l
    by_cases p : l=j <;> simp [move,p]
  have u := (hasDerivAt_id' d).sub_const d
  have v : HasDerivAt (fun x => measurement n (move (move b j d) j x) r)
      (if r=j then (-1:ℂ)^(j-1)*kappa n (move b j d) j else 0) (d-d) := by
    rw [sub_self]; exact h
  simpa only [Function.comp_def,e,mul_one] using v.comp (h:=fun x => x-d) d u

theorem row_shift (hb : Good b) (hj : 3 ≤ j) (hjn : j ≤ n) (hr : r < j) (d : ℂ) :
    measurement n (move b j d) r = measurement n b r := by
  have h (s : ℂ) := line_deriv hb hj hjn hr.le s
  simp only [ite_eq_right hr.ne] at h
  simpa only [move_zero] using flat_line h d 0

/-- Each row uses only the indicated prefix, not the full tail. -/
theorem tail_independent (hb : Good b) (h : Before j b c) (hj : 3 ≤ j) (hr : r < j) (n : ℕ) :
    measurement n b r = measurement n c r := by
  by_cases e : j ≤ n+1
  · let f (i l : ℕ) := if l < i then c l else b l
    have start : f j = b := by
      funext l
      by_cases hl : l<j
      · simp [f,hl,h l hl]
      · simp [f,hl]
    have eq (i : ℕ) (lo : j ≤ i) (hi : i ≤ n+1) :
        measurement n b r = measurement n (f i) r := by
      induction i, lo using Nat.le_induction with
      | base => rw [start]
      | succ i hi' ih =>
        have ok : Good (f i) := by
          constructor
          · simp [f,show 0 < i by omega,← h 0 (by omega),hb.zero]
          · simp [f,show 1 < i by omega,← h 1 (by omega),hb.one]
        have step : f (i+1) = move (f i) i (c i-b i) := by
          funext l
          by_cases he : l=i
          · subst l; simp [move,f]
          · simp [move,f,he,show l < i+1 ↔ l < i by omega]
        rw [step,row_shift ok (by omega) (by omega) (by omega)]
        exact ih (by omega)
    refine (eq (n+1) e le_rfl).trans (row_congr ?_ _)
    intro l hl
    simp [f,hl]
  · exact row_congr (fun l hl => h l (by omega)) r

end InverseI5
