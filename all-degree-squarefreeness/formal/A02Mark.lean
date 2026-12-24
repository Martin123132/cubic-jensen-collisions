import A01Trial

namespace CubicHeat.Sieve

theorem size_mark (p i : ℕ) (a : Array ℕ) (fuel : ℕ) :
    (mark p i a fuel).size = a.size := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ d ih =>
    rw [mark]
    split
    · rw [ih,Array.size_set]
    · rfl

lemma smaller {w v p : ℕ} (h : w ∣ v) (t : 1 < v) (r : p ∣ v → v ≤ p) :
    p ∣ w → w ≤ p :=
  fun g => (Nat.le_of_dvd (by omega) h).trans (r (dvd_trans g h))

theorem mark_spec {p j v : ℕ} (hp : 2 ≤ p) (i : ℕ) (a : Array ℕ) (fuel : ℕ)
    (atj : a[j]? = some v) (hv : 1 < v) :
    ∃ w, (mark p i a fuel)[j]? = some w ∧ 1 < w ∧ w ∣ v ∧
      (i ≤ j → j-i < fuel → p ∣ j-i → p ∣ w → w ≤ p) := by
  induction fuel generalizing i a v with
  | zero => exact ⟨v,atj,hv,dvd_refl _,fun _ h => by omega⟩
  | succ d ih =>
    have jj := (Array.getElem?_eq_some_iff.mp atj).choose
    rw [mark]
    split
    · rename_i hi
      by_cases eq : i = j
      · subst j
        have z : a[i] = v := by simpa [Array.getElem?_eq_getElem hi] using atj
        have u := strip_spec p v hp hv
        obtain ⟨w,t,pos,dv,_⟩ := ih (i+p) (a.set i (strip p a[i]))
          (by rw [Array.getElem?_set, ite_eq_left rfl,z]) u.1
        exact ⟨w,t,pos,dvd_trans dv u.2.1,fun _ _ _ => smaller dv u.1 u.2.2⟩
      have c : (a.set i (strip p a[i]))[j]? = some v := by
        rw [Array.getElem?_set, ite_eq_right eq,atj]
      obtain ⟨w,t,pos,dv,g⟩ := ih (i+p) _ c hv
      refine ⟨w,t,pos,dv,?_⟩
      intro l h e
      have z := Nat.le_of_dvd (by omega) e
      exact g (by omega) (by omega) (by rw [← Nat.sub_sub];exact Nat.dvd_sub e (dvd_refl _))
    · exact ⟨v,atj,hv,dvd_refl _,fun l => by omega⟩

lemma firstIndex {p lo j : ℕ} (hp : 2 ≤ p) (d : p ∣ lo+j) :
    (p-lo%p)%p ≤ j ∧ p ∣ j-(p-lo%p)%p := by
  have z : p ∣ lo%p+j := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_comm,Nat.add_mod_mod,Nat.add_comm,Nat.mod_eq_zero_of_dvd d]
  have h := Nat.mod_lt lo (by omega : p>0)
  by_cases e : lo%p=0
  · simpa [e] using z
  rw [Nat.mod_eq_of_lt (show p-lo%p < p by omega)]
  have b := Nat.le_of_dvd (by omega) z
  exact ⟨by omega,by rw [show j-(p-lo%p) = lo%p+j-p by omega]; exact Nat.dvd_sub z (dvd_refl _)⟩

end CubicHeat.Sieve
