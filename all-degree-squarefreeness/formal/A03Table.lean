import A02Mark

namespace CubicHeat.Sieve

theorem filled_size (a : Array ℕ) (lo f : ℕ) : (fill lo a f).size = a.size+f := by
  induction f generalizing lo a with
  | zero => rfl
  | succ f ih => rw [fill,ih,Array.size_push]; omega

theorem filled_get {j : ℕ} (lo f : ℕ) (a : Array ℕ)
    (h : ∀ i < a.size, a[i]? = some (lo+i)) (l : j < a.size+f) :
    (fill (lo+a.size) a f)[j]? = some (lo+j) := by
  induction f generalizing a with
  | zero => exact h j l
  | succ f ih =>
    rw [fill]
    let b := a.push (lo+a.size)
    have s : b.size=a.size+1 := Array.size_push ..
    have w := ih b (by
      intro i e
      unfold b
      rw [Array.getElem?_push]
      split
      · congr 2;omega
      exact h i (by omega)) (by omega)
    rw [s,← Nat.add_assoc] at w
    exact w

lemma fold_size (lo : ℕ) (a : Array ℕ) (ps : List ℕ) :
    (ps.foldl (pass lo) a).size = a.size := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,ih,pass,size_mark]

theorem fold_spec {lo j v : ℕ} (a : Array ℕ) (ps : List ℕ)
    (h : a[j]? = some v) (hv : 1<v) (div : v ∣ lo+j) (ok : ∀ p ∈ ps, 2 ≤ p) :
    ∃ w, (ps.foldl (pass lo) a)[j]? = some w ∧ 1<w ∧ w ∣ v ∧
      ∀ p ∈ ps, p ∣ w → w ≤ p := by
  induction ps generalizing a v with
  | nil => exact ⟨v,h,hv,dvd_refl _,by simp⟩
  | cons p ps ih =>
    have hp := ok p (by simp)
    have jj := (Array.getElem?_eq_some_iff.mp h).choose
    obtain ⟨u,t,hu,uv,m⟩ := mark_spec hp ((p-lo%p)%p) a a.size h hv
    obtain ⟨w,r,hw,wu,b⟩ := ih (pass lo a p) t hu (dvd_trans uv div)
      (fun q g => ok q (List.mem_cons_of_mem _ g))
    refine ⟨w,r,hw,dvd_trans wu uv,?_⟩
    intro q l e
    rcases List.mem_cons.mp l with rfl|g
    · obtain ⟨first,mult⟩ := firstIndex hp (dvd_trans e (dvd_trans wu (dvd_trans uv div)))
      exact smaller wu hu (m first (by omega) mult) e
    exact b q g e

def Valid (a : Array ℕ) (lo : ℕ) : Prop :=
  ∀ i (h : i < a.size), (a[i]).Prime ∧ a[i] ∣ lo+i

theorem table_size (lo len : ℕ) : (table lo len).size = len := by
  simp [table,fold_size,filled_size]

theorem table_valid {lo len : ℕ} (low : 2 ≤ lo) (high : lo+len ≤ 10726905041) :
    Valid (table lo len) lo := by
  intro i g
  have l : i < len := by rwa [table_size] at g
  have s := filled_get (j:=i) lo len (Array.emptyWithCapacity len) (by simp) (by simpa)
  change (fill lo (Array.emptyWithCapacity len) len)[i]? = some (lo+i) at s
  obtain ⟨w,h,hw,d,b⟩ := fold_spec _ divisors s (by omega) (dvd_refl _) (fun _ => validDivisor)
  change (table lo len)[i]? = some w at h
  rw [Array.getElem?_eq_getElem g,Option.some.injEq] at h
  rw [h]
  refine ⟨?_,d⟩
  by_contra bad
  have z := Nat.minFac_sq_le_self (by omega) bad
  have mp := Nat.minFac_prime (by omega : w ≠ 1)
  have bound : w.minFac < 103601 := by
    have := Nat.le_of_dvd (by omega) d
    by_contra! q
    nlinarith
  have f := b _ (member mp bound) (Nat.minFac_dvd w)
  nlinarith

end CubicHeat.Sieve
