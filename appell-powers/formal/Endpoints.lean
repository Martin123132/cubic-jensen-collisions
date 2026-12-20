import Sturm
import ColdEnd

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem cold_opp (n : ℕ) {x : ℝ} (hx : x < 0) : Opp 0 1 n x := by
  intro hz
  rw [at_cold] at hz
  cases n with
  | zero => simp [cold,P] at hz
  | succ n =>
    rw [W_diff,eval_mul,eval_C,at_cold,mul_left_comm]
    change ((n:ℝ)+1) * (cold (n+2) x * val 0 1 n x) < 0
    rw [at_cold]
    exact mul_neg_of_pos_of_neg (by positivity) (cold_sturm n hx hz)

def below (n : ℕ) : Finset ℝ := (rootsR 0 1 n).filter (· < 0)

theorem in_below (n : ℕ) {x : ℝ} (hx : x < 0) :
    x ∈ below n ↔ val 0 1 n x = 0 := by simp [below,hx]

theorem below_end (n : ℕ) : ∀ᶠ x in 𝓝[<] (0:ℝ), cut (below n) x = (below n).card :=
  cut_left _ (fun _ h => (Finset.mem_filter.mp h).2)

theorem cold_neg (n : ℕ) : (below n).card = n/3 := by
  induction n with
  | zero => simp [below,rootsR,W]
  | succ n ih =>
    obtain ⟨x,hx,h1,h2,hx0⟩ := ((flag_bot 0 1 n).and ((cut_bot (below (n+1))).and
      ((cut_bot (below n)).and (eventually_lt_atBot 0)))).exists
    obtain ⟨y,hy,h3,h4,hy0⟩ := ((cold_flag n).and ((below_end (n+1)).and
      ((below_end n).and self_mem_nhdsWithin))).exists
    have e := balance (isPreconnected_Iio (a := (0:ℝ))) (A := below (n+1)) (B := below n)
      (fun _ h => inter_step (cold_opp n h) (in_below _ h) (in_below _ h))
      (show x ∈ Set.Iio (0:ℝ) from hx0) hy0
    rw [hx,h1,h2,hy,h3,h4] at e
    split at e <;> omega

theorem cold_card (n : ℕ) :
    (rootsR 0 1 n).card = n/3 + if n%3 = 0 then 0 else 1 := by
  have hv := fun x => congrFun (at_cold n) x
  have hs : rootsR 0 1 n = if n%3 = 0 then below n else insert 0 (below n) := by
    ext x
    rcases lt_trichotomy x 0 with h|rfl|h
    · split <;> simp [below,h,h.ne]
    · split
      · rename_i he
        simp [below,hv,((cold_origin n).1 he).ne']
      · rename_i he
        simp [hv,(cold_origin n).2 he]
    · split <;> simp [below,h.not_gt,h.ne',hv,(cold_pos n h).ne']
  rw [hs]
  split
  · simp [cold_neg]
  · rw [Finset.card_insert_of_notMem (by simp [below]),cold_neg]

theorem herm_pos_val (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < val 1 0 m x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 => simp [val,W,hx]
    | n+2 =>
      rw [herm_rec]
      exact add_pos (mul_pos hx (ih (n+1) (by omega))) (mul_pos (by positivity) (ih n (by omega)))

theorem herm_origin (m : ℕ) : val 1 0 m 0 = 0 ↔ m%2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 => norm_num [val,W]
    | n+2 =>
      rw [herm_rec,zero_mul,zero_add,mul_eq_zero,ih n (by omega)]
      have h : (1:ℝ)*(n+1) ≠ 0 := by positivity
      simp only [h,false_or]
      omega

theorem herm_pos (m : ℕ) : (rootsR 1 0 m).card = m%2 := by
  have ht : ∀ x ∈ rootsR 1 0 m, x = 0 := by
    intro x hx
    rw [in_roots] at hx
    rcases lt_trichotomy x 0 with h|h|h
    · have e := scale 1 0 (-1) x m
      rw [hx,mul_zero] at e
      norm_num at e
      exact ((herm_pos_val m (neg_pos.mpr h)).ne' e).elim
    · exact h
    · exact ((herm_pos_val m h).ne' hx).elim
  by_cases he : m%2 = 1
  · have h0 := (in_roots 1 0 m 0).mpr ((herm_origin m).mpr he)
    have hh : rootsR 1 0 m = {0} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨ht x,fun hx => hx.symm ▸ h0⟩
    rw [hh,Finset.card_singleton,he]
  · have h0 : rootsR 1 0 m = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact he ((herm_origin m).mp ((in_roots _ _ _ _).mp ((ht x hx) ▸ hx)))
    rw [h0,Finset.card_empty]; omega

#print axioms cold_neg
#print axioms cold_card
#print axioms herm_pos
end CubicAppell.Census
