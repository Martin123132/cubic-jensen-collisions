import Transport
import Lists

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

abbrev Tuple (n : ℕ) := Fin n → ℂ
variable {n : ℕ}

def src (u : Tuple n) : ℂ[X] := ∏ i, (X-C (u i))

theorem src_monic (u : Tuple n) : (src u).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem src_degree (u : Tuple n) : (src u).natDegree = n := by
  unfold src
  rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C _).ne_zero)]
  simp

theorem src_roots (u : Tuple n) : entries u = (src u).roots := by
  apply entries_of_eval
  intro x
  simp [src,eval_prod]

theorem recover {P : ℂ[X]} (h : P.Monic) {u : Tuple n} (e : entries u = P.roots) :
    src u = P := by
  apply Polynomial.funext
  intro x
  rw [entries_eval h e,entries_eval (src_monic _) (src_roots u)]

theorem src_zero : src (0 : Tuple n) = X^n := by simp [src]

theorem src_scale (u : Tuple n) (c : ℂ) :
    src (c • u) = (src u).scaleRoots c := by
  by_cases h : c = 0
  · subst c
    rw [zero_smul,src_zero,scaleRoots_zero,src_degree,(src_monic u).leadingCoeff,one_smul]
  apply recover ((monic_scaleRoots_iff _).mpr (src_monic u))
  rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr h),← src_roots,entries,entries,Multiset.map_map]
  rfl

def val (u : Tuple n) (z : Plane) : ℂ := (heat z.1 (src u)).eval z.2
def slope (u : Tuple n) (z : Plane) : ℂ := (heat z.1 (src u)).derivative.eval z.2

theorem unshifted (u : Tuple n) : Nearby.shifted n 0 (src u) =
    (fun i => (src u).coeff i.val) := by
  funext i
  simp [Nearby.shifted]

theorem val_expansion (u : Tuple n) (z : Plane) :
    val u z = act J (n := n) (fun i => (src u).coeff i.val) z := by
  simpa [val,unshifted] using translated (src_degree u) 0 z

theorem slope_expansion (u : Tuple n) (z : Plane) :
    slope u z = act K (n := n) (fun i => (src u).coeff i.val) z := by
  simpa [slope,unshifted] using translated_deriv (src_degree u) 0 z

theorem val_scale (u : Tuple n) (c : ℂ) (z : Plane) :
    val (c • u) (zoom c z) = c^n * val u z := by
  rw [val_expansion,val_expansion,src_scale]
  simp only [act,coeff_scaleRoots,src_degree,scaleJ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (src u).coeff i.val * c^(n-i.val) * (c^i.val * J i.val z) =
    (c^(n-i.val)*c^i.val)*((src u).coeff i.val * J i.val z) by ring,
    ← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

theorem slope_scale (hn : 0 < n) (u : Tuple n) {c : ℂ} (hc : c ≠ 0) (z : Plane) :
    slope (c • u) (zoom c z) = c^(n-1) * slope u z := by
  apply mul_left_cancel₀ hc
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hn,slope_expansion,slope_expansion,src_scale]
  simp only [act,coeff_scaleRoots,src_degree,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm c,scaleK]
  rw [show (src u).coeff i.val * c^(n-i.val) * (c^i.val * K i.val z) =
    (c^(n-i.val)*c^i.val)*((src u).coeff i.val * K i.val z) by ring,
    ← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

end Forward
