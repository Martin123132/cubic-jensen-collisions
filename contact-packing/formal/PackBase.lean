import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

def Valid (F : Type*) [Field F] (n : ℕ) : Prop :=
  ringChar F = 0 ∨ n < ringChar F

theorem Valid.nz {n : ℕ} (h : Valid F n) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (k : F) ≠ 0 := by
  intro he
  have hd := (ringChar.spec F k).mp he
  rcases h with h | h
  · rw [h, zero_dvd_iff] at hd
    omega
  · have := Nat.le_of_dvd hk hd
    omega

open scoped Classical in
def sites (P : F[X]) : Finset F :=
  P.roots.toFinset.filter fun a => P.derivative.eval a = 0

theorem mem_sites {P : F[X]} (hp : P ≠ 0) (a : F) :
    a ∈ sites P ↔ P.eval a = 0 ∧ P.derivative.eval a = 0 := by
  classical
  simp only [sites, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

def lin (s : Finset F) := ∏ a ∈ s, (X - C a)

theorem lin_monic (s : Finset F) : (lin s).Monic :=
  monic_prod_X_sub_C id s

theorem lin_degree (s : Finset F) : (lin s).natDegree = s.card := by
  exact natDegree_finsetProd_X_sub_C_eq_card s (id : F → F)

theorem lin_eval (s : Finset F) (a : F) : (lin s).eval a = 0 ↔ a ∈ s := by
  change (lin s).IsRoot a ↔ _
  rw [← mem_roots (lin_monic s).ne_zero, lin, roots_prod_X_sub_C]
  rfl

theorem lin_sep (s : Finset F) : (lin s).Separable :=
  (separable_prod_X_sub_C_iff' (f := id) (s := s)).mpr fun _ _ _ _ e => e

theorem lin_simple (s : Finset F) {a : F} (ha : a ∈ s) : (lin s).derivative.eval a ≠ 0 := by
  obtain ⟨u,v,h⟩ := lin_sep s
  intro hd
  have e := congrArg (eval a) h
  simp [(lin_eval s a).mpr ha,hd] at e

theorem lin_dvd {s : Finset F} {R : F[X]} (h : ∀ a ∈ s, R.eval a = 0) : lin s ∣ R := by
  by_cases hr : R = 0
  · rw [hr]; exact dvd_zero _
  change (s.val.map fun a => X - C a).prod ∣ R
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hr s.val).mpr
  exact (Multiset.le_iff_subset s.nodup).mpr fun a ha => (mem_roots hr).mpr (h a ha)

end Packing
