import QuarticDegree
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

variable {ι : Type} (t : Finset ι) (p : ℂ[X]) (f : ι → ℂ)

theorem all_roots (hp : p ≠ 0) (hc : t.card = p.natDegree)
    (hr : ∀ i ∈ t, p.eval (f i) = 0) (hi : Set.InjOn f t) :
    p.roots = t.val.map f := by
  have hn : (t.val.map f).Nodup :=
    t.nodup.map_on (fun _ hx _ hy h => hi hx hy h)
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset hn).mpr
    intro a ha
    obtain ⟨i,hi',rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_roots hp).mpr (hr i hi')
  · rw [Multiset.card_map,← Finset.card_def,hc]
    exact card_roots' _

theorem separable_of_roots (hp : p ≠ 0) (hc : t.card = p.natDegree)
    (hr : ∀ i ∈ t, p.eval (f i) = 0) (hi : Set.InjOn f t) :
    p.Separable := by
  apply (nodup_roots_iff_of_splits hp (IsAlgClosed.splits p)).mp
  rw [all_roots t p f hp hc hr hi]
  exact t.nodup.map_on (fun _ hx _ hy h => hi hx hy h)

theorem transverse_value (hp : p ≠ 0) (hc : t.card = p.natDegree)
    (hr : ∀ i ∈ t, p.eval (f i) = 0) (hi : Set.InjOn f t) (i : ι) (hit : i ∈ t) :
    p.derivative.eval (f i) =
      p.leadingCoeff * ∏ j ∈ t.erase i, (f i - f j) := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    (splits_iff_card_roots.mp (IsAlgClosed.splits _))
  rw [all_roots t p f hp hc hr hi,Multiset.map_map] at h
  change C p.leadingCoeff * (∏ j ∈ t, (X - C (f j))) = p at h
  rw [← Finset.mul_prod_erase _ _ hit] at h
  conv_lhs => rw [← h]
  rw [derivative_C_mul,derivative_mul]
  simp [eval_prod]

def pre (n : ℕ) (c : ℂ) : ℂ :=
  ((-1)^(n*(n-1)/2)*c)⁻¹ * c^(n-1)

theorem pre_ne (n : ℕ) {c : ℂ} (hc : c ≠ 0) : pre n c ≠ 0 := by
  unfold pre
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc)) (pow_ne_zero _ hc)

theorem disc_product (hp : p ≠ 0) (hn : 0 < p.natDegree) (hc : t.card = p.natDegree)
    (hr : ∀ i ∈ t, p.eval (f i) = 0) (hi : Set.InjOn f t) :
    p.discr = pre p.natDegree p.leadingCoeff *
      ∏ i ∈ t, (p.leadingCoeff * ∏ j ∈ t.erase i, (f i - f j)) := by
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le p) (IsAlgClosed.splits _),
    all_roots t p f hp hc hr hi,Multiset.map_map] at h
  have eqn : (∏ i ∈ t, p.derivative.eval (f i)) =
      ∏ i ∈ t, (p.leadingCoeff * ∏ j ∈ t.erase i, (f i - f j)) :=
    Finset.prod_congr rfl (transverse_value t p f hp hc hr hi)
  have hh : p.leadingCoeff^(p.natDegree-1) * (∏ i ∈ t, p.derivative.eval (f i)) =
      (-1)^(p.natDegree*(p.natDegree-1)/2) * p.leadingCoeff * p.discr := h
  have hc' := leadingCoeff_ne_zero.mpr hp
  rw [pre,← eqn,mul_assoc,hh,inv_mul_cancel_left₀
    (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) hc')]

#print axioms disc_product

end CubicAppell.Quartic
