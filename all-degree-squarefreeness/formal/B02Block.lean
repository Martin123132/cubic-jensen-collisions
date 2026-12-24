import B01Scan

namespace CubicHeat.Sieve

set_option maxRecDepth 4096
attribute [local irreducible] table

def Need (mid : Bool) (n : ℕ) : Prop :=
  if mid then
    Witness 0 281 n ∧ Witness 100000 42 n ∧ Witness 4096 15 n ∧ Witness 512 6 n ∧ Witness 40 2 n
  else
    Witness 0 381 n ∧ Witness 145000 22 n ∧ Witness 4096 9 n ∧ Witness 74 2 n

theorem block_sound {mid : Bool} {lo len n : ℕ}
    (small : 720752 ≤ lo) (large : lo+len ≤ 10726905041)
    (h : testBlock mid lo len = true) (l : lo ≤ n) (r : n < lo+len) :
    Need mid n := by
  have bottom : 2 ≤ lo-400 := by clear h; omega
  have top : lo-400+(len+400) ≤ 10726905041 := by clear h; omega
  have v : Valid (table (lo-400) (len+400)) (lo-400) := table_valid bottom top
  have upper : n < lo-400+(table (lo-400) (len+400)).size := by rw [table_size];clear h v; omega
  have c {k d} (z : covers (table (lo-400) (len+400)) (lo-400) lo k d = true) : Witness k d n :=
    covers_sound v (by omega) (by omega) l upper z
  cases mid <;> simp only [testBlock,Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨c h.1.1.1,c h.1.1.2,c h.1.2,c h.2⟩
  · exact ⟨c h.1.1.1.1,c h.1.1.1.2,c h.1.1.2,c h.1.2,c h.2⟩

theorem run_sound {mid : Bool} {lo step count n : ℕ}
    (small : 720752 ≤ lo) (large : lo+step*count ≤ 10726905041)
    (h : run mid lo step count = true) (l : lo ≤ n) (r : n < lo+step*count) :
    Need mid n := by
  induction count generalizing lo with
  | zero => simp at r; omega
  | succ k ih =>
    rw [run,Bool.and_eq_true] at h
    rw [Nat.mul_succ] at r large
    by_cases e : n < lo+step
    · exact block_sound small (by omega) h.1 l e
    exact ih (by omega) (by omega) h.2 (by omega) (by omega)

theorem region_sound {mid : Bool} {lo len n : ℕ}
    (small : 720752 ≤ lo) (large : lo+len ≤ 10726905041)
    (h : region mid lo len = true) (l : lo ≤ n) (r : n < lo+len) :
    Need mid n := by
  rw [region, Bool.and_eq_true] at h
  by_cases e : n < lo+200000*(len/200000)
  · exact run_sound small (by omega) h.1 l e
  exact block_sound (by omega) (by omega) h.2 (by omega) (by omega)

def AllJobs : Prop :=
  ∀ (mid : Bool) (i : ℕ), i < (if mid then 5 else 49) → ticket mid i = true

theorem jobs_sound (a : AllJobs) {mid : Bool} {n : ℕ}
    (lo : startN mid ≤ n) (hi : n < endN mid) : Need mid n := by
  let j := (n-startN mid)/200000000
  have small : 720752 ≤ startN mid := by cases mid <;> decide
  have large : endN mid ≤ 10726905041 := by cases mid <;> decide
  have h : j < (if mid then 5 else 49) := by
    unfold j
    cases mid <;> simp [startN,endN] at * <;> omega
  apply region_sound (h := a mid j h)
  all_goals simp only [partLen,partLo,j]; omega

end CubicHeat.Sieve
