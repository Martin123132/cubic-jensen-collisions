import A03Table

namespace CubicHeat.Sieve

/-- A timestamp refers to one prime divisor at an already visited point. -/
def Seen (cut dist limit next : ℕ) : Prop :=
  limit = 0 ∨ ∃ p x : ℕ, p.Prime ∧ p ∣ x ∧ (if cut=0 then p=x else cut<p) ∧
    x < next ∧ limit = x+dist

def Witness (cut dist n : ℕ) : Prop :=
  ∃ p x : ℕ, p.Prime ∧ p ∣ x ∧ (if cut=0 then p=x else cut<p) ∧
    x ≤ n ∧ n ≤ x+dist

lemma update {a : Array ℕ} {lo cut dist i u : ℕ}
    (v : Valid a lo) (h : i < a.size) (seen : Seen cut dist u (lo+i)) :
    Seen cut dist (if good cut a[i] (lo+i) then lo+i+dist else u) (lo+(i+1)) := by
  split
  · rename_i e
    refine .inr ⟨a[i],lo+i,(v i h).1,(v i h).2,?_,by omega,rfl⟩
    by_cases z : cut=0 <;> simpa [good,z] using e
  rcases seen with s|⟨p,x,hp,d,c,l,r⟩
  · exact .inl s
  exact .inr ⟨p,x,hp,d,c,by omega,r⟩

lemma scan_sound {a : Array ℕ} {lo start cut dist n : ℕ}
    (v : Valid a lo) (pos : 0 < start) (target : start ≤ n)
    (i u f : ℕ) (seen : Seen cut dist u (lo+i))
    (l : lo+i ≤ n) (r : n < lo+i+f) (ok : scan a lo start cut dist i u f = true) :
    Witness cut dist n := by
  induction f generalizing i u with
  | zero => omega
  | succ f ih =>
    rw [scan] at ok
    split at ok
    · rename_i h
      have s := update v h seen
      dsimp only at ok
      generalize (if good cut a[i] (lo+i) then lo+i+dist else u) = deadline at ok s
      split at ok
      · contradiction
      rename_i b
      by_cases e : n=lo+i
      · have hi : n ≤ deadline := by
          simp only [Bool.and_eq_true,decide_eq_true_eq] at b
          omega
        rcases s with z|⟨p,x,hp,d,c,t,w⟩
        · omega
        exact ⟨p,x,hp,d,c,by omega,by omega⟩
      exact ih _ _ s (by omega) (by omega) ok
    · contradiction

theorem covers_sound {a : Array ℕ} {lo start cut dist n : ℕ}
    (v : Valid a lo) (pos : 0 < start) (l : lo ≤ n)
    (t : start ≤ n) (r : n < lo+a.size) (h : covers a lo start cut dist = true) :
    Witness cut dist n :=
  scan_sound v pos t 0 0 a.size (.inl rfl) (by omega) (by omega) h

end CubicHeat.Sieve
