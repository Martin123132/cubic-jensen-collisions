import Quadratic
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

/-- The reduced record through n: omit row 2, retain every row from 3 to n. -/
def Short (n : ℕ) (b c : ℕ → ℂ) :=
  ∀ r, 0 < r → r ≤ n → r ≠ 2 → measurement n b r = measurement n c r

def Same (n k : ℕ) (b c : ℕ → ℂ) :=
  ∀ r, 0 < r → r ≤ k → measurement n b r = measurement n c r

def Active (n : ℕ) (b : ℕ → ℂ) (i : ℕ) :=
  3 ≤ i ∧ i ≤ n ∧ kappa n b i ≠ 0

/-- Empty support or a single odd slot among logarithmic slots 3 through n. -/
def Sparse (n : ℕ) (b : ℕ → ℂ) :=
  (∀ i, ¬ Active n b i) ∨
    ∃ i, Active n b i ∧ Odd i ∧ ∀ j, Active n b j → j=i

theorem Short.starts (h : Short n b c) (hb : Good b) (hc : Good c) (hn : 3 ≤ n) :
    Before 3 b c := by
  have e := first_change hb hc hn
  rw [h 1 (by decide) (by omega) (by decide), sub_self] at e
  intro i hi
  interval_cases i
  · rw [hb.zero,hc.zero]
  · rw [hb.one,hc.one]
  · exact (sub_eq_zero.mp e.symm).symm

theorem short_iff_same (hb : Good b) (hc : Good c) (hn : 3 ≤ n) :
    Short n b c ↔ Same n n b c := by
  refine ⟨fun h r hr he => ?_,fun h r hr he _ => h r hr he⟩
  by_cases e : r=2
  · exact tail_independent hb (h.starts hb hc hn) le_rfl (by omega) n
  · exact h r hr he e

theorem Short.flip (h : Short n b c) (hc : Good c) (hn : 3 ≤ n) :
    Short n b (mirror c) := by
  intro r hr hrn h2
  rw [mirror_row hc hn hrn]
  exact h r hr hrn h2

theorem aligned (hb : Good b) (hc : Good c) (hn : 3 ≤ n) (h : Short n b c)
    (hk : k ≤ n+1) (a : ∀ i, i < k → Active n b i → kappa n c i = kappa n b i) :
    Before k b c := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases low : j < 3
    · exact h.starts hb hc hn j low
    have prev : Before j b c := fun i hi => ih i hi (by omega)
    have hjn : j ≤ n := by omega
    apply slot_from_log hb hc prev (by omega) hjn
    by_cases z : kappa n b j = 0
    · have g := (row_square_iff hb hc prev (by omega) hjn).mp (h j (by omega) hjn (by omega))
      rw [z] at g ⊢
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with e|e
      · exact e
      · symm; simpa using e
    · exact (a j hj ⟨by omega,hjn,z⟩).symm

theorem unmirror (h : Before k b (mirror c)) : Before k (mirror b) c := by
  intro i hi
  have g : ((-1:ℂ)^i)^2=1 := by rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [mirror,h i hi,mirror,← mul_assoc,← sq,g,one_mul]

theorem sparse_recovers (hb : Good b) (hc : Good c) (hn : 3 ≤ n) (hs : Sparse n b)
    (h : Short n b c) : Before (n+1) b c ∨ Before (n+1) (mirror b) c := by
  rcases hs with e|⟨j,hj,odd,only⟩
  · exact .inl (aligned hb hc hn h le_rfl (fun i _ a => (e i a).elim))
  have lower : Before j b c := aligned hb hc hn h (by have := hj.2.1; omega)
    (fun i hi a => (hi.ne (only i a)).elim)
  have g := (row_square_iff hb hc lower hj.1 hj.2.1).mp
    (h j (by have := hj.1;omega) hj.2.1 (by have := hj.1;omega))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with e|e
  · left
    exact aligned hb hc hn h le_rfl (fun i _ a => by rw [only i a,e])
  · right
    apply unmirror
    apply aligned hb hc.mir hn (h.flip hc hn) le_rfl
    intro i _ a
    rw [only i a,k_mirror hc,odd.neg_one_pow,neg_one_mul,e]

end InverseI5
