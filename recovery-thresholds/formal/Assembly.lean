import Displacement
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open InverseI2 (Vec Jets entry slope)
variable {n m : ℕ}

theorem axis_entry {L : Vec m → Vec m} (h : ContDiff ℂ 1 L)
    (x : Vec m) (i j : Fin m) :
    HasDerivAt (fun s : ℂ => L (x + s • Pi.single j 1) i)
      (entry (fderiv ℂ L x) i j) 0 := by
  let g := fun s : ℂ => x + s • (Pi.single j (1:ℂ) : Vec m)
  have hg : HasDerivAt g (Pi.single j 1) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const (Pi.single j (1:ℂ) : Vec m)).const_add x)
  have hl : HasFDerivAt L (fderiv ℂ L x) (g 0) := by
    rw [show g 0 = x by simp [g]]
    exact (h.differentiable one_ne_zero _).hasFDerivAt
  have cp := (hasFDerivAt_apply (𝕜:=ℂ) i (L (g 0))).comp (g 0) hl
  exact cp.comp_hasDerivAt (f:=g) 0 hg

theorem data_entries (t a : ℂ) (i j : Fin m) (hij : i ≤ j) :
    entry (fderiv ℂ (InverseI2.slope (data t a)) 0) i j =
      if i=j then InverseI2.mixed a (m+3-i.val) i.val else 0 := by
  have h : ContDiff ℂ 1 (InverseI2.slope (data (m:=m) t a)) :=
    contDiff_pi.mpr fun _ => data_C1 _ _ _ _ _
  have f := axis_entry h 0 i j
  have e := marked_slope t a (by omega : 4 ≤ m+3-j.val) (by omega : m+3-j.val ≤ m+3)
    (m+3+i.val) (by omega)
  change HasDerivAt (fun s : ℂ => data t a (m+3+i.val) 1
    (0 + s • (Pi.single j (1:ℂ) : Vec m))) _ 0 at f
  simp only [zero_add,data_slope,centre,coords_axis] at f
  rw [f.unique e]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left (by omega),ite_eq_left rfl, Nat.sub_sub_self (by omega)]
  · rw [ite_eq_right he,ite_eq_right (by omega)]

theorem data_at_base (t a : ℂ) (m r : ℕ) (hr : r ≤ 2*m+3) :
    data t a r 1 (0 : Vec m) =
      if r=2*m+3 then InverseI2.pivot a (m+1) else 0 := by
  have h := equation_eleven t a (by omega : 3 ≤ m+3) (by omega : 2 ≤ m+3)
      le_rfl r (by omega)
  rw [data_slope,coord_base,slopeAt,h.deriv,show 2*(m+3)-3=2*m+3 by omega,
    show m+3-2=m+1 by omega,InverseI2.pivot,InverseI2.cat_coeff]

theorem genuine_jets (m : ℕ) (t a : ℂ) : Jets m a (data t a) where
  smooth := data_C1 t a m
  before _ hr := data_low t a hr
  flat r hr := (data_at_base t a m r hr.le).trans (ite_eq_right hr.ne)
  upper i j h := (data_entries t a i j h.le).trans (ite_eq_right h.ne)
  signed i := (data_entries t a i i le_rfl).trans (ite_eq_left rfl)
  last := (data_at_base t a m _ le_rfl).trans (ite_eq_left rfl)

def bound (m : ℕ) (t a : ℂ) :=
  (range (2*m+4)).sup fun r => (packet m t a r).natDegree

def shiftedInput (t a : ℂ) (p : ℂ × Vec m) := move (centre t a p.2) (m+3) p.1

theorem actual_row (t a : ℂ) (r : ℕ) (hr : r ≤ 2*m+3) (p : ℂ × Vec m) :
    InverseI2.row (bound m t a) (data t a r) p =
      measurement (m+3) (shiftedInput t a p) r := by
  have hd : (packet m t a r).natDegree ≤ bound m t a :=
    le_sup (f:=fun r => (packet m t a r).natDegree) (mem_range.mpr (by omega : r<2*m+4))
  have hl : (line t a r p.2).natDegree < bound m t a+3 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  rw [shiftedInput,← line_eval, Polynomial.eval_eq_sum_range' hl,InverseI2.row]
  refine sum_congr rfl fun i _ => ?_
  rw [line,Polynomial.coeff_map,mul_comm]
  rfl

theorem shifted_pairs (m : ℕ) (t a : ℂ) (ha : a ≠ 0)
    (U : Set (ℂ × Vec m)) (hU : U ∈ 𝓝 0) :
    ∃ (d : ℂ) (y : Vec m), d ≠ 0 ∧ (d,y) ∈ U ∧ (-d,y) ∈ U ∧
      (∀ r, r < 2*m+3 → measurement (m+3) (shiftedInput t a (d,y)) r =
          measurement (m+3) (shiftedInput t a (-d,y)) r) ∧
      measurement (m+3) (shiftedInput t a (d,y)) (2*m+3) ≠
        measurement (m+3) (shiftedInput t a (-d,y)) (2*m+3) := by
  obtain ⟨d,y,nd,hp,hm,hf,hn⟩ := InverseI2.first_difference ha (bound m t a)
    _ (genuine_jets m t a) U hU
  refine ⟨d,y,nd,hp,hm,fun r hr => ?_,?_⟩
  · rw [← actual_row t a r hr.le,← actual_row t a r hr.le];exact hf _ hr
  · rw [← actual_row t a _ le_rfl,← actual_row t a _ le_rfl];exact hn

end InverseI4
