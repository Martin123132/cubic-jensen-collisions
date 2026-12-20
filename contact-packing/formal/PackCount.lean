import PackBound
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
open scoped Classical
variable {F : Type*} [Field F]

def doubles (P : F[X]) := {x : F | P.rootMultiplicity x = 2}

theorem exact_multiplicity {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q : F) (x : F) :
    x ∈ sites (poly q n) ↔ (poly q n).rootMultiplicity x = 2 := by
  have hp := (shape q n).1.ne_zero
  constructor
  · intro h
    have hx : X - C x ∣ lin (sites (poly q n)) :=
      dvd_iff_isRoot.mpr ((lin_eval _ _).mpr h)
    obtain ⟨B,hB⟩ := factor_sites _ hp
    have hh := (mem_sites hp x).mp h
    refine le_antisymm ((rootMultiplicity_le_iff hp x 2).mpr ?_)
      ((le_rootMultiplicity_iff hp).mpr ((pow_dvd_pow_of_dvd hx 2).trans
        (dvd_of_mul_right_eq _ hB.symm)))
    rintro ⟨R,hr⟩
    apply double hn hv q x hh.1 hh.2
    rw [hr]
    simp [pow_succ,derivative_mul]
  · intro h
    obtain ⟨R,hr⟩ := (le_rootMultiplicity_iff hp).mp h.ge
    rw [mem_sites hp,hr]
    simp [pow_two,derivative_mul]

theorem counted {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q : F) :
    (doubles (poly q n)).Finite ∧
    (doubles (poly q n)).ncard = (sites (poly q n)).card := by
  have h : doubles (poly q n) = (sites (poly q n) : Set F) :=
    Set.ext fun x => (exact_multiplicity hn hv q x).symm
  rw [h]
  exact ⟨Finset.finite_toSet _,Set.ncard_coe_finset _⟩

-- A gcd cannot contribute a further factor: its root would also be a
-- contact, making it a repeated root of the first derivative.
theorem gcd_count [IsAlgClosed F] {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q : F) :
    (EuclideanDomain.gcd (poly q n) (poly q n).derivative).natDegree = (doubles (poly q n)).ncard := by
  rw [(counted hn hv q).2]
  let P := poly q n
  let G := EuclideanDomain.gcd P P.derivative
  have hp : P ≠ 0 := (shape q n).1.ne_zero
  have h1 : G ∣ P := EuclideanDomain.gcd_dvd_left _ _
  have h2 : G ∣ P.derivative := EuclideanDomain.gcd_dvd_right _ _
  have hg : G ≠ 0 := ne_zero_of_dvd_ne_zero hp h1
  have hd : lin (sites P) ∣ G :=
    EuclideanDomain.dvd_gcd (lin_dvd fun a ha => ((mem_sites hp a).mp ha).1)
      (lin_dvd fun a ha => ((mem_sites hp a).mp ha).2)
  obtain ⟨R,hr⟩ := hd
  have hR : R.natDegree = 0 := by
    by_contra h
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root R (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
    change R.eval a = 0 at ha
    have hz : G.eval a = 0 := by rw [hr,eval_mul,ha,mul_zero]
    obtain ⟨B,hB⟩ := h1
    obtain ⟨D,hD⟩ := h2
    have hz1 : P.eval a = 0 := (congrArg (eval a) hB).trans (by rw [eval_mul,hz,zero_mul])
    have hz2 : P.derivative.eval a = 0 := (congrArg (eval a) hD).trans (by rw [eval_mul,hz,zero_mul])
    have he := (lin_eval _ _).mpr ((mem_sites hp a).mpr ⟨hz1,hz2⟩)
    apply double hn hv q a hz1 hz2
    change P.derivative.derivative.eval a = 0
    rw [hD,hr]
    simp [derivative_mul,he,ha]
  have hr0 : R ≠ 0 := fun e => hg (hr.trans (by rw [e,mul_zero]))
  change G.natDegree = (sites P).card
  rw [hr,natDegree_mul (lin_monic _).ne_zero hr0,hR,add_zero,lin_degree]

#print axioms exact_multiplicity
#print axioms gcd_count
end Packing
