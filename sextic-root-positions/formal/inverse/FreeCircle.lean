import RootPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {n : ℕ} {r : ℝ}

/-- n candidate boundaries, separated by more than 2r; the centre itself
    misses all n forbidden annuli. -/
def fence (r : ℝ) (k : Fin n) := (2*(k.val:ℝ)+1)*r + (k.val+1:ℝ)*r/n

theorem fence_bounds (hr : 0 < r) (k : Fin n) :
    r < fence r k ∧ fence r k ≤ 2*n*r := by
  have i : (k.val:ℝ)+1 ≤ n := by exact_mod_cast k.isLt
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have pos : 0 < (k.val+1:ℝ)*r/n := by positivity
  have hi := mul_le_mul_of_nonneg_right i hr.le
  have top : (k.val+1:ℝ)*r/n ≤ r := (div_le_iff₀ hn).mpr (by linarith)
  unfold fence
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) hr.le]
  · linarith

theorem fence_gap (hr : 0 < r) {k l : Fin n} (h : k < l) :
    fence r k + 2*r < fence r l := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have i : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from h)
  have g := mul_le_mul_of_nonneg_right i hr.le
  have small : (k.val+1:ℝ)*r/n < (l.val+1:ℝ)*r/n :=
    div_lt_div_of_pos_right (by linarith) hn
  unfold fence; linarith

theorem free_circle (u : Fin n → ℂ) (i : Fin n) (hr : 0 < r) :
    ∃ a : ℝ, r < a ∧ a ≤ 2*n*r ∧ ∀ j, r < |dist (u i) (u j) - a| := by
  suffices ∃ k : Fin n, ∀ j, r < |dist (u i) (u j) - fence r k| by
    obtain ⟨k,hk⟩ := this
    exact ⟨fence r k,(fence_bounds hr _).1,(fence_bounds hr _).2,hk⟩
  by_contra! he
  choose j hj using he
  have sep {k l : Fin n} (h : k < l) (e : j k = j l) : False := by
    have a := (abs_le.mp (hj k)).2
    rw [e] at a
    linarith [(abs_le.mp (hj l)).1,fence_gap hr h]
  have inj : Function.Injective j := by
    intro k l eq
    rcases lt_trichotomy k l with h|h|h
    · exact (sep h eq).elim
    · exact h
    exact (sep h eq.symm).elim
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj i
  have a := (abs_le.mp (hj k)).1
  rw [hk,dist_self] at a
  linarith [(fence_bounds hr k).1]

/-- A multiset equality of tags pairs all copies, including repeated values. -/
theorem match_tags {A : Type} {S T : Multiset ℂ} {tag : ℂ → A} {d : ℝ}
    (h : S.map tag = T.map tag)
    (small : ∀ x ∈ S, ∀ y : ℂ, tag x = tag y → dist x y ≤ d) :
    Matched d S T := by
  classical
  induction S using Multiset.induction_on generalizing T with
  | empty =>
    have ht : T = 0 := by simpa using h.symm
    subst T
    exact ⟨0,by simp,by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨y,hy,e,rem⟩ := (Multiset.map_eq_cons tag T (s.map tag) (tag x)).mpr
      (by rw [← h,Multiset.map_cons])
    obtain ⟨w,hw,hv,c⟩ := ih rem.symm
      (fun a ha => small a (Multiset.mem_cons_of_mem ha))
    refine ⟨(x,y) ::ₘ w,?_,?_,?_⟩
    · rw [Multiset.map_cons,hw]
    · rw [Multiset.map_cons,hv]; exact Multiset.cons_erase hy
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | m
    · exact small x (by simp) y e.symm
    exact c z m

end Inverse
