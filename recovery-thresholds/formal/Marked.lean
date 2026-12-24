import Regularity
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open PowerSeries
variable {n i : ℕ} {t a : ℂ}

abbrev Track (n i : ℕ) (t a : ℂ) := ∀ s, Flux n n (vary t a i s)
def W (F : Track n i t a) (q m l : ℕ) (s : ℂ) := coeff q ((F s).W m l)

def lag (F : Track n i t a) (q m l p : ℕ) (s : ℂ) :=
  if p ≤ q then W F (q-p) (m+p) l s else 0

theorem axis_step (F : Track n i t a) (hi : 4 ≤ i) (hin : i ≤ n)
    (q m l : ℕ) :
    W F q (m+2) l = fun s =>
      ((n:ℂ)-m) * W F q m l s - W F q (m+1) (l+1) s -
      t * lag F q m l 2 s - a * lag F q m l 3 s - s * lag F q m l i s := by
  funext s
  have hs : coeff q (∑ p ∈ Icc 2 n, wt (vary t a i s) p * (F s).W (m+p) l) =
      t * lag F q m l 2 s + a * lag F q m l 3 s + s * lag F q m l i s := by
    rw [map_sum]
    have e (p : ℕ) : coeff q (wt (vary t a i s) p * (F s).W (m+p) l) =
        (if p=2 then t * lag F q m l p s else 0) +
        (if p=3 then a * lag F q m l p s else 0) +
        (if p=i then s * lag F q m l p s else 0) := by
      rw [coeff_wt]
      unfold lag W vary move logs
      split_ifs <;> first | (exfalso;omega) | ring
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib]
    simp [mem_Icc,show 2≤n by omega, show 3≤n by omega,show 2 ≤ i by omega,hin]
  unfold W
  rw [(F s).step,map_sub,map_sub,hs,show hC = PowerSeries.C from rfl,coeff_C_mul]
  ring

def tip (a : ℂ) (i m q d : ℕ) :=
  if q+2*i=3*(d+2) ∧ i ≤ q then markedEdge a i m (d+2-i) else 0

theorem mark_source (F : Track n i t a) (hi : 4 ≤ i) (hin : i ≤ n)
    (m q l d : ℕ) (hd : m+2+l+d=n) (hq : q+2*i ≤ 3*(d+2)) :
    lag F q m l i 0 =
      if q+2*i=3*(d+2) ∧ i ≤ q then edge a (m+i-1) (d+2-i) else 0 := by
  have hk (j : ℕ) (hj : 4 ≤ j) (_ : j ≤ n) : vary t a i 0 j = 0 := by
    simp [vary,move,logs,show j≠2 by omega,show j≠3 by omega]
  have ha : vary t a i 0 3 = a := by simp [vary,move,logs]
  unfold lag W
  split
  · rw [show m+i=m+i-1+1 by omega,(F 0).cubic (by omega) hk (q-i) _ l
      (d+2-i) (by omega) (by omega),ha]
    split_ifs <;> first | rfl | (exfalso;omega)
  · rw [ite_eq_right (by omega)]


theorem tip_step (a : ℂ) (i m q d : ℕ) (hi : 4 ≤ i) :
    tip a i (m+1) q d = -tip a i m q d -
    a * (if 3 ≤ q then tip a i (m+2) (q-3) (d-1) else 0) -
    (if q+2*i=3*(d+2) ∧ i ≤ q then edge a (m+i-1) (d+2-i) else 0) := by
  by_cases e : q+2*i=3*(d+2) ∧ i ≤ q
  · unfold tip
    rw [ite_eq_left e,ite_eq_left e,ite_eq_left (by omega : 3 ≤ q),ite_eq_left e,
      edge_mark _ _ _ _ hi]
    split_ifs <;> first | (exfalso;omega) | (rw [show d+2-i-1=d-1+2-i by omega]) | ring
  · unfold tip
    split_ifs <;> first | (exfalso; omega) | ring

theorem marked_jet (F : Track n i t a) (hi : 4 ≤ i) (hin : i ≤ n)
    (reg : ∀ q m l, DifferentiableAt ℂ (W F q m l) 0)
    (q m l d : ℕ) (hd : m+1+l+d=n) (hq : q+2*i ≤ 3*(d+2)) :
    HasDerivAt (W F q (m+1) l) (tip a i m q d) 0 := by
  induction q using Nat.strong_induction_on generalizing m l d with
  | h q ih =>
    induction m using Nat.strong_induction_on generalizing l d with
    | h m im =>
      match m with
      | 0 =>
        have eq (s : ℂ) := (F s).first l (by omega)
        have zero : tip a i 0 q d = 0 := by simp [tip,markedEdge]
        rw [zero]
        unfold W
        simp only [eq]
        exact hasDerivAt_const _ _
      | m+1 =>
        have low : HasDerivAt (W F q m l) 0 0 := by
          cases m with
          | zero => unfold W; simp only [Flux.base]; exact hasDerivAt_const _ _
          | succ m =>
            have h := im m (by omega) l (d+2) (by omega) (by omega)
            rwa [tip,ite_eq_right (by omega)] at h
        have sec : HasDerivAt (fun s => lag F q m l 2 s) 0 0 := by
          by_cases e : 2 ≤ q
          · simp only [lag,ite_eq_left e]
            have h := ih (q-2) (by omega) (m+1) l d (by omega) (by omega)
            rwa [tip,ite_eq_right (by omega)] at h
          · simp only [lag,ite_eq_right e]; exact hasDerivAt_const _ _
        have third : HasDerivAt (fun s => lag F q m l 3 s)
            (if 3 ≤ q then tip a i (m+2) (q-3) (d-1) else 0) 0 := by
          by_cases e : 3 ≤ q
          · simp only [lag,ite_eq_left e]
            exact ih (q-3) (by omega) (m+2) l (d-1) (by omega) (by omega)
          · simp only [lag,ite_eq_right e]; exact hasDerivAt_const _ _
        have diff : DifferentiableAt ℂ (lag F q m l i) 0 := by
          unfold lag
          by_cases e : i ≤ q
          · simp only [ite_eq_left e]; exact reg _ _ _
          · simp only [ite_eq_right e]; exact differentiableAt_const _
        have h := (((((low.const_mul ((n:ℂ)-m)).sub
          (im m (by omega) (l+1) d (by omega) hq)).sub (sec.const_mul t)).sub
          (third.const_mul a)).sub ((hasDerivAt_id' (0:ℂ)).fun_mul diff.hasDerivAt))
        rw [axis_step F hi hin,tip_step a i m q d hi,← mark_source F hi hin m q l d hd hq]
        simp only [zero_mul,mul_zero,zero_sub,sub_zero,one_mul,add_zero] at h
        exact h


theorem multiply_back {A B : ℂ → R} {v : ℂ} {D : ℕ}
    (ha : Regular A) (hz : ∀ q, q ≤ D → coeff q (B 0) = 0)
    (hb : ∀ q, q ≤ D → HasDerivAt (fun s => coeff q (B s)) (if q=D then v else 0) 0)
    (q : ℕ) (hq : q ≤ D) :
    HasDerivAt (fun s => coeff q (A s * B s))
      (if q=D then constantCoeff (A 0)*v else 0) 0 := by
  simp only [coeff_mul]
  let b (p : ℕ × ℕ) : ℂ := if p.2=D then coeff p.1 (A 0)*v else 0
  have val : ∑ p ∈ antidiagonal q, b p = if q=D then constantCoeff (A 0)*v else 0 := by
    rw [sum_eq_single_of_mem (0,q) (by simp)]
    · simp [b,coeff_zero_eq_constantCoeff_apply]
    · rintro ⟨x,y⟩ h ne
      rw [mem_antidiagonal] at h
      have e : ¬(x=0 ∧ y=q) := fun ⟨e,f⟩ => ne (Prod.ext e f)
      dsimp only at h
      exact ite_eq_right (by dsimp;omega)
  rw [← val]
  apply HasDerivAt.fun_sum
  intro p hp
  rw [mem_antidiagonal] at hp
  have h := (ha p.1).hasDerivAt.fun_mul (hb p.2 (by omega))
  rw [hz p.2 (by omega),mul_zero,zero_add] at h
  unfold b
  split
  · rwa [ite_eq_left (by assumption)] at h
  · rwa [ite_eq_right (by assumption),mul_zero] at h

theorem mixed_read (F : Track n i t a) (hi : 4 ≤ i) (hin : i ≤ n)
    (reg : ∀ q m l, DifferentiableAt ℂ (W F q m l) 0)
    {A : ℂ → R} (ha : Regular A) (nz : constantCoeff (A 0) ≠ 0)
    (r : ℕ) (hr : r ≤ 2*n-i) :
    HasDerivAt (fun s => coeff (2*r) (H^n * (A s * (-(F s).W 2 0))) / constantCoeff (A 0))
      (if r=2*n-i then InverseI2.mixed a i (n-i) else 0) 0 := by
  let B := fun s => -(F s).W 2 0
  let D := 3*n-2*i
  have hz (q : ℕ) (hq : q ≤ D) : coeff q (B 0) = 0 := by
    have hk (j : ℕ) (hj : 4 ≤ j) (_ : j ≤ n) : vary t a i 0 j = 0 := by
      simp [vary,move,logs,show j≠2 by omega,show j≠3 by omega]
    unfold B
    rw [map_neg,(F 0).cubic (by omega) hk q 1 0 (n-2) (by omega) (by unfold D at hq;omega),
      ite_eq_right (by unfold D at hq;omega),neg_zero]
  have hb (q : ℕ) (hq : q ≤ D) : HasDerivAt (fun s => coeff q (B s))
      (if q=D then InverseI2.mixed a i (n-i) else 0) 0 := by
    have h := (marked_jet F hi hin reg q 1 0 (n-2) (by omega) (by unfold D at hq;omega)).neg
    have e : -tip a i 1 q (n-2) = if q=D then InverseI2.mixed a i (n-i) else 0 := by
      unfold tip D
      split_ifs <;> first | (exfalso;omega) | (rw [neg_zero]) | skip
      rw [markedEdge, InverseI2.mixed,show 1+i-2=i-1 by omega,
        show 1+i-1=i-1+1 by omega,show n-2+2=n by omega,pow_succ]
      ring
    rw [e] at h
    simp only [B,map_neg]
    exact h
  simp only [H,coeff_X_pow_mul']
  by_cases p : n ≤ 2*r
  · simp only [ite_eq_left p]
    have h := (multiply_back ha hz hb (2*r-n) (by unfold D;omega)).div_const (constantCoeff (A 0))
    by_cases e : r=2*n-i
    · rw [ite_eq_left e]
      rwa [ite_eq_left (by unfold D;omega),mul_div_cancel_left₀ _ nz] at h
    · rw [ite_eq_right e]
      rwa [ite_eq_right (by unfold D;omega),zero_div] at h
  · simp only [ite_eq_right p,zero_div,ite_eq_right (by omega : r ≠ 2*n-i)]
    exact hasDerivAt_const _ _

end InverseI4
