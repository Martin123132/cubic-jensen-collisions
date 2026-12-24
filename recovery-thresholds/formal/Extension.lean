import Alignment
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

theorem Before.chain {d : ℕ → ℂ} (e : Before j b c) (h : Before k c d) (hj : j ≤ k) :
    Before j b d := fun i hi => (e i hi).trans (h i (hi.trans_le hj))

/-- Extend a matching partial source, keeping the entire chosen prefix of ordinary
    coefficients. No nonzero-root condition is required on the later quadratics. -/
theorem complete (hc : Good c) (hj : 2 ≤ j) (hjn : j ≤ n) (h : Same n j b c) :
    ∃ d, Good d ∧ Before (j+1) c d ∧ Same n n b d := by
  have step (k : ℕ) (lo : j ≤ k) (hi : k ≤ n) :
      ∃ d, Good d ∧ Before (j+1) c d ∧ Same n k b d := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨c,hc,fun _ _ => rfl,h⟩
    | succ k low ih =>
      obtain ⟨d,hd,hcd,hbd⟩ := ih (by omega)
      obtain ⟨f,hf,hdf,last⟩ := hit_row hd (by omega) hi (measurement n b (k+1))
      refine ⟨f,hf,hcd.chain hdf (by omega),?_⟩
      intro i hip hik
      rcases hik.lt_or_eq with lt|rfl
      · exact (hbd i hip (by omega)).trans (tail_independent hd hdf (by omega) lt n)
      · exact last.symm
  exact step n hjn le_rfl

def Switch (n : ℕ) (b : ℕ → ℂ) (j : ℕ) :=
  Active n b j ∧ (Even j ∨ ∃ i, Active n b i ∧ i < j ∧ Odd i)

theorem find_switch (h : ¬ Sparse n b) : ∃ j, Switch n b j := by
  by_cases e : ∃ j, Active n b j ∧ Even j
  · obtain ⟨j,a,g⟩ := e
    exact ⟨j,a,.inl g⟩
  have odd (j : ℕ) (a : Active n b j) : Odd j :=
    (Nat.even_or_odd j).resolve_left (fun ev => e ⟨j,a,ev⟩)
  by_contra none
  apply h
  by_cases u : ∃ i, Active n b i
  · obtain ⟨i,a⟩ := u
    refine .inr ⟨i,a,odd i a,?_⟩
    intro j g
    rcases lt_trichotomy j i with lt|eq|gt
    · exact (none ⟨i,a,.inr ⟨j,g,lt,odd j g⟩⟩).elim
    · exact eq
    · exact (none ⟨j,g,.inr ⟨i,a,gt,odd i a⟩⟩).elim
  · exact .inl (fun j a => u ⟨j,a⟩)

theorem nonopposite {z : ℂ} (h : z ≠ 0) (e : z = -z) : False :=
  h (by linear_combination e / 2)

theorem switch_source (hb : Good b) (sw : Switch n b j) :
    ∃ d, Good d ∧ Same n n b d ∧ ¬ Before (n+1) b d ∧ ¬ Before (n+1) (mirror b) d := by
  obtain ⟨⟨hj,hjn,nz⟩,reason⟩ := sw
  obtain ⟨c,hc,bc,e⟩ := set_log hb (by omega) hjn (-kappa n b j)
  have h : Same n j b c := by
    intro i _ hi
    rcases hi.lt_or_eq with lt|rfl
    · exact tail_independent hb bc hj lt n
    · apply (row_square_iff hb hc bc hj hjn).mpr
      rw [e,neg_sq]
  obtain ⟨d,hd,cd,bad⟩ := complete hc (by omega) hjn h
  have atj : kappa n d j = -kappa n b j := (cd.logs hc hd n j (by omega)).symm.trans e
  refine ⟨d,hd,bad,?_,?_⟩
  · intro bd
    exact nonopposite nz ((bd.logs hb hd n j (by omega)).trans atj)
  · intro bd
    have refl (i : ℕ) (hi : i ≤ j) : (-1:ℂ)^i*kappa n b i = kappa n d i := by
      rw [← k_mirror hb]
      exact bd.logs hb.mir hd n i (by omega)
    rcases reason with ev|⟨i,⟨_,_,hi⟩,lt,odd⟩
    · have g := (refl j le_rfl).trans atj
      rw [ev.neg_one_pow,one_mul] at g
      exact nonopposite nz g
    · have g := refl i lt.le
      rw [odd.neg_one_pow,neg_one_mul,← (bc.chain cd (by omega)).logs hb hd n i lt] at g
      exact nonopposite hi g.symm

end InverseI5
