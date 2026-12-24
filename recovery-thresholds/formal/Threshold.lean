import Nonuniqueness
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open InverseI2 (Vec)
variable {n N : ℕ}

theorem raw_C1 (N j : ℕ) : ContDiff ℂ 1 (fun v : Vec N => raw v j) := by
  match j with
  | 0 | 1 => simp only [raw];exact contDiff_const
  | j+2 =>
    by_cases e : j<N
    · simp only [raw,dite_eq_left e]; exact contDiff_apply ℂ ℂ _
    · simp only [raw,dite_eq_right e]; exact contDiff_const

theorem meas_C1 (hn : 0 < n) (r : ℕ) :
    ContDiff ℂ 1 (fun v : Vec (n-1) => measurement n (raw v) r) := by
  let p := taylorPoly n raw (raw_C1 (n-1)) r
  have e : (fun v : Vec (n-1) => measurement n (raw v) r) = (p.coeff 0).val := by
    funext v
    have h := taylor_value (raw_C1 (n-1)) (fun _ => rfl) hn r 0 v
    have z : move (raw v) n 0 = raw v := by ext; simp [move]
    rw [z,← Polynomial.eval_map,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map] at h
    exact h.symm
  rw [e]
  exact (p.coeff 0).property

def odd (n : ℕ) (v : Vec (n-1)) : Vec (n-1) :=
  fun i => measurement n (raw v) (2*i.val+1)

theorem raw_change (hn : 3 ≤ n) (t a : ℂ) (j : Fin (n-1)) (s : ℂ) :
    raw (star n t a + s • Pi.single j 1) = move (cubic n t a) (j.val+2) s := by
  funext r
  rw [← raw_star hn t a]
  match r with
  | 0 | 1 => simp [raw,move]
  | l+2 =>
    by_cases hl : l<n-1
    · by_cases h : (⟨l,hl⟩ : Fin (n-1)) = j
      · subst j; simp [raw,move,hl]
      · have ne : l ≠ j.val := fun hh => h (Fin.ext hh)
        simp [raw,move,hl,Pi.single_eq_of_ne h,ne]
    · simp [raw,move,hl,show l ≠ j.val by omega]

theorem odd_entries (hn : 3 ≤ n) (t a : ℂ) (i j : Fin (n-1)) (h : i ≤ j) :
    InverseI2.entry (fderiv ℂ (odd n) (star n t a)) i j =
      if i=j then InverseI2.pivot a i.val else 0 := by
  have hs : ContDiff ℂ 1 (odd n) := contDiff_pi.mpr fun _ => meas_C1 (by omega) _
  have e := axis_entry hs (star n t a) i j
  simp only [odd,raw_change hn] at e
  have g := equation_eleven t a hn (by omega : 2 ≤ j.val+2)
    (by omega) (2*i.val+1) (by omega)
  rw [e.unique g,Nat.add_sub_cancel,InverseI2.pivot,InverseI2.cat_coeff]
  by_cases p : i=j
  · subst j; rw [ite_eq_left (by omega),ite_eq_left rfl]
  · rw [ite_eq_right p,ite_eq_right (by omega)]

theorem odd_local (hn : 3 ≤ n) (t a : ℂ) (ha : a ≠ 0) :
    ∃ U ∈ 𝓝 (star n t a), Set.InjOn (odd n) U := by
  have hs : ContDiff ℂ 1 (odd n) := contDiff_pi.mpr fun _ => meas_C1 (by omega) _
  exact InverseI2.odd_inverse ha _ _ hs.contDiffAt
    (fun i j h => (odd_entries hn t a i j h.le).trans (ite_eq_right h.ne))
    (fun i => (odd_entries hn t a i i le_rfl).trans (ite_eq_left rfl))


def recordPrefix (n L : ℕ) (v : Vec (n-1)) : Vec L :=
  fun r => measurement n (raw v) (r.val+1)

theorem at_threshold (hn : 3 ≤ n) (t a : ℂ) (ha : a ≠ 0)
    (L : ℕ) (hl : 2*n-3 ≤ L) :
    ∃ U ∈ 𝓝 (star n t a), Set.InjOn (recordPrefix n L) U := by
  obtain ⟨U,hu,inj⟩ := odd_local hn t a ha
  refine ⟨U,hu,fun v hv w hw e => inj hv hw ?_⟩
  funext i
  exact congrFun e (⟨2*i.val,by omega⟩ : Fin L)

theorem below_threshold (hn : 3 ≤ n) (t a : ℂ) (ha : a ≠ 0)
    (L : ℕ) (hl : L < 2*n-3) (U : Set (Vec (n-1))) (hu : U ∈ 𝓝 (star n t a)) :
    ∃ v ∈ U, ∃ w ∈ U, recordPrefix n L v = recordPrefix n L w ∧ v ≠ w ∧ v ≠ reflect w := by
  obtain ⟨v,hv,w,hw,hne,hnot,eq,_⟩ := nonuniqueness hn t a ha U hu
  exact ⟨v,hv,w,hw,funext fun j => eq (j.val+1) (by omega),hne,hnot⟩

/-- Prefixes count coefficients, starting at one, not individual collision events. -/
theorem sharp_local (hn : 3 ≤ n) (t a : ℂ) (ha : a ≠ 0)
    (L : ℕ) (_bound : L ≤ n*(n-1)/2) :
    (∃ U ∈ 𝓝 (star n t a), Set.InjOn (recordPrefix n L) U) ↔ 2*n-3 ≤ L := by
  refine ⟨?_, at_threshold hn t a ha L⟩
  rintro ⟨U,hu,inj⟩
  by_contra! h
  obtain ⟨_,hv,_,hw,eq,ne,_⟩ := below_threshold hn t a ha L h U hu
  exact ne (inj hv hw eq)

end InverseI4
