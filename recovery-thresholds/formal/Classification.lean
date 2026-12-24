import Extension
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

variable {v w : Vec (n-1)}

theorem raw_good {N : ℕ} (v : Vec N) : Good (raw v) := ⟨rfl,rfl⟩

theorem raw_reflect {N : ℕ} (v : Vec N) : raw (reflect v) = mirror (raw v) := by
  funext i
  match i with
  | 0 | 1 => simp [mirror,raw]
  | j+2 =>
    by_cases e : j<N
    · simp [mirror,raw,e,reflect]
    · simp [mirror,raw,e]

theorem raw_pick (hb : Good b) (n : ℕ) : Before (n+1) b (raw (pick (n-1) b)) := by
  intro i hi
  match i with
  | 0 => exact hb.zero
  | 1 => exact hb.one
  | j+2 => simp [raw,show j < n-1 by omega,pick]

theorem agree_iff : Before (n+1) (raw v) (raw w) ↔ w=v := by
  refine ⟨?_,fun e => by rw [e]; exact fun _ _ => rfl⟩
  intro h
  funext i
  simpa [raw,i.isLt] using (h (i.val+2) (by omega)).symm

theorem prefix_iff :
    recordPrefix n k v = recordPrefix n k w ↔ Same n k (raw v) (raw w) := by
  constructor
  · intro h r hr hk
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact congrFun h (⟨i,by omega⟩ : Fin k)
  · intro h
    funext i
    exact h (i.val+1) (by omega) (by omega)

def sparseRecord (n : ℕ) (v : Vec (n-1)) : Vec (n-1) :=
  fun i => measurement n (raw v) (if i.val=0 then 1 else i.val+2)

theorem sparse_iff (hn : 3 ≤ n) :
    sparseRecord n v = sparseRecord n w ↔ Short n (raw v) (raw w) := by
  constructor
  · intro h r hr hnr h2
    by_cases e : r=1
    · simpa [sparseRecord,e] using congrFun h (⟨0,by omega⟩ : Fin (n-1))
    · simpa [sparseRecord,show r-2 ≠ 0 by omega,show r-2+2=r by omega] using
        congrFun h (⟨r-2,by omega⟩ : Fin (n-1))
  · intro h
    funext i
    unfold sparseRecord
    split <;> apply h <;> omega

theorem sparse_prefix (hn : 3 ≤ n) :
    sparseRecord n v = sparseRecord n w ↔ recordPrefix n n v = recordPrefix n n w := by
  rw [sparse_iff hn,prefix_iff,short_iff_same (raw_good _) (raw_good _) hn]

/-- Identification of a specified source vs. all centred monic inputs of this degree. -/
def Identifies (n k : ℕ) (v : Vec (n-1)) : Prop :=
  ∀ w, recordPrefix n k v = recordPrefix n k w → w=v ∨ w=reflect v

theorem alternative (d : ℕ → ℂ) (hd : Good d) (h : Same n k (raw v) d)
    (ne : ¬ Before (n+1) (raw v) d) (nr : ¬ Before (n+1) (mirror (raw v)) d) :
    ∃ w, recordPrefix n k v = recordPrefix n k w ∧ w ≠ v ∧ w ≠ reflect v := by
  have agree := raw_pick hd n
  refine ⟨pick (n-1) d,prefix_iff.mpr ?_,?_,?_⟩
  · intro r lo hi
    exact (h r lo hi).trans (row_congr agree r)
  · intro e
    rw [e] at agree
    exact ne agree.reverse
  · intro e
    rw [e,raw_reflect] at agree
    exact nr agree.reverse

theorem prefix_fibre (hn : 3 ≤ n) (hs : Sparse n (raw v)) :
    recordPrefix n n v = recordPrefix n n w ↔ w=v ∨ w=reflect v := by
  constructor
  · intro h
    have g := sparse_recovers (raw_good v) (raw_good w) hn hs
      ((sparse_iff hn).mp ((sparse_prefix hn).mpr h))
    rw [← raw_reflect,agree_iff,agree_iff] at g
    exact g
  · rintro (rfl|rfl)
    · rfl
    · apply prefix_iff.mpr
      rw [raw_reflect]
      exact fun r _ hr => (mirror_row (raw_good _) hn hr).symm

theorem classification (hn : 3 ≤ n) (v : Vec (n-1)) :
    Identifies n n v ↔ Sparse n (raw v) := by
  refine ⟨fun h => ?_,fun h w => (prefix_fibre hn h).mp⟩
  by_contra notSparse
  obtain ⟨j,hj⟩ := find_switch notSparse
  obtain ⟨d,hd,same,ne,nr⟩ := switch_source (raw_good v) hj
  obtain ⟨w,eq,x,y⟩ := alternative d hd same ne nr
  exact y ((h w eq).resolve_left x)

end InverseI5
