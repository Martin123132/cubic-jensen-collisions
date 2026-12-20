import QuarticJet
import QuarticInverse

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

theorem smoothP (m : ℕ) :
    ContDiff ℂ ⊤ (fun t : Space => (P t.2.1 m).eval t.2.2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [P]; fun_prop
    | j+3 =>
      have h0 := ih j (by omega)
      have h1 := ih (j+1) (by omega)
      have h2 := ih (j+2) (by omega)
      simp only [P.eq_4 _ j,eval_add,eval_mul,eval_C,eval_X]
      fun_prop

theorem smoothP' (m : ℕ) :
    ContDiff ℂ ⊤ (fun t : Space => (P t.2.1 m).derivative.eval t.2.2) := by
  cases m with
  | zero => simp [P]; fun_prop
  | succ n =>
    have h := smoothP n
    simp only [appell,eval_mul,eval_C]
    fun_prop

def chartF (m : ℕ) (t : Space) : Space :=
  (t.1, (F m t.2.1 t.1).eval t.2.2, (F m t.2.1 t.1).derivative.eval t.2.2)

theorem smoothChart (m : ℕ) : ContDiff ℂ ⊤ (chartF m) := by
  apply ContDiff.prodMk (by fun_prop : ContDiff ℂ ⊤ (fun t : Space => t.1))
  apply ContDiff.prodMk
  · simp only [F,U,at_quarter,eval_add,eval_finsetSum,eval_mul,eval_C]
    apply (smoothP m).add
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul (by fun_prop) (smoothP _)
  · simp only [F,U,at_quarter,map_add,derivative_sum,derivative_C_mul,eval_add,eval_finsetSum,
      eval_mul,eval_C]
    apply (smoothP' m).add
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul (by fun_prop) (smoothP' _)

structure Branch (m : ℕ) (v a : ℂ) (q x : ℂ → ℂ) : Prop where
  analytic_q : AnalyticAt ℂ q 0
  analytic_x : AnalyticAt ℂ x 0
  q_zero : q 0 = v
  x_zero : x 0 = a
  slope_q : HasDerivAt q (slope v a) 0
  contact : ∀ᶠ r in 𝓝 0, (F m (q r) r).eval (x r) = 0 ∧
    (F m (q r) r).derivative.eval (x r) = 0
  unique : ∀ᶠ y in 𝓝 ((0,v,a) : Space), (F m y.2.1 y.1).eval y.2.2 = 0 →
    (F m y.2.1 y.1).derivative.eval y.2.2 = 0 → y.2.1 = q y.1 ∧ y.2.2 = x y.1

theorem branch (m : ℕ) (v a : ℂ) (h : (P v m).eval a = 0)
    (hd : (P v m).derivative.eval a = 0) :
    ∃ q x, Branch m v a q x := by
  let z : Space := (0,v,a)
  let b := (P v m).derivative.derivative.eval a
  have hb : b ≠ 0 := by
    unfold b
    match m with
    | 0 => simp [P] at h
    | 1 => simp [P] at hd
    | n+2 => exact noTriple v a n h hd
  have hz : chartF m z = 0 := by
    simp [chartF,z,at_zero,h,hd,Prod.mk_eq_zero]
  have hc := (smoothChart m).contDiffAt (x := z)
  let L := fderiv ℂ (chartF m) z
  have hl : HasFDerivAt (chartF m) L z := (hc.differentiableAt (by simp)).hasFDerivAt
  have hl0 : ∀ t, (L t).1 = t.1 := by
    have eqn := hl.fst.unique (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt
    intro t
    exact DFunLike.congr_fun eqn t
  have hr : HasDerivAt (fun r : ℂ => (r,v,a)) e 0 :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have hq : HasDerivAt (fun q : ℂ => ((0:ℂ),q,a)) u v :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hx : HasDerivAt (fun x : ℂ => ((0:ℂ),v,x)) w a :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have h1 : (L u).2.1 = b :=
    ((heat_partial m a v).unique (hl.comp_hasDerivAt_of_eq v hq rfl).snd.fst).symm
  have ex : F m v 0 = P v m := at_zero _ _
  have h2 : (L w).2.1 = 0 := by
    have h' : (L w).2.1 = (F m v 0).derivative.eval a :=
      (((F m v 0).hasDerivAt a).unique (hl.comp_hasDerivAt_of_eq a hx rfl).snd.fst).symm
    rwa [ex,hd] at h'
  have h3 : (L w).2.2 = b := by
    have h' : (L w).2.2 = (F m v 0).derivative.derivative.eval a :=
      (((F m v 0).derivative.hasDerivAt a).unique (hl.comp_hasDerivAt_of_eq a hx rfl).snd.snd).symm
    rwa [ex] at h'
  have h4 : (L e).2.1 = -slope v a*b :=
    (((quartic_partial m v a).unique (hl.comp_hasDerivAt_of_eq 0 hr rfl).snd.fst).symm).trans
      (jet_four _ _ _ h hd)
  obtain ⟨Z,hZ,ez,hcZ,hs,hu⟩ := axial_inverse (chartF m) z hz hc L hl b (slope v a)
    hb hl0 h1 h2 h3 h4
  refine ⟨fun r => (Z r).2.1,fun r => (Z r).2.2,?_,?_,?_,?_,hs,?_,?_⟩
  · exact hZ.contDiffAt.snd.fst.analyticAt
  · exact hZ.contDiffAt.snd.snd.analyticAt
  · rw [ez]
  · rw [ez]
  · filter_upwards [hcZ] with r er
    have e0 : (Z r).1 = r := congrArg Prod.fst er
    have pair := congrArg Prod.snd er
    change ((F m (Z r).2.1 (Z r).1).eval (Z r).2.2,
      (F m (Z r).2.1 (Z r).1).derivative.eval (Z r).2.2) = ((0:ℂ),(0:ℂ)) at pair
    rw [e0,Prod.mk.injEq] at pair
    exact pair
  · filter_upwards [hu] with y hy
    intro hy0 hy1
    have ht := hy y.1 (by simp only [chartF,axis,hy0,hy1])
    exact ⟨congrArg (fun t : Space => t.2.1) ht,congrArg (fun t : Space => t.2.2) ht⟩

#print axioms branch

end CubicAppell.Quartic
