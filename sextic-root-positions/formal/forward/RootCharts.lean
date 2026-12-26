import SharpModel

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

/-- R5's implicit chart with two complex parameter slots. -/
theorem branches {f : Plane → ℂ → ℂ} {a b : ℂ}
    (cf : ContDiff ℂ 1 (fun x : Plane × ℂ => f x.1 x.2))
    (ha : f 0 a = 0) (hd : HasDerivAt (f 0) b a) (hb : b ≠ 0) :
    ∃ z : Plane → ℂ, z 0 = a ∧ ContDiffAt ℂ 1 z 0 ∧ ∀ᶠ h in 𝓝 0, f h (z h) = 0 := by
  let F : Plane × ℂ → ℂ := fun x => f x.1 x.2
  have cd : ContDiffAt ℂ 1 F (0,a) := cf.contDiffAt
  let L := fderiv ℂ F (0,a) ∘L ContinuousLinearMap.inr ℂ Plane ℂ
  have hi : Function.Injective L.toLinearMap := by
    suffices hin : ∀ x, L x = 0 → x = 0 by
      intro x y e
      apply sub_eq_zero.mp
      apply hin
      rw [map_sub]; exact sub_eq_zero.mpr e
    intro x hx
    have hv : HasDerivAt (fun z : ℂ => a+z*x) x 0 := by
      simpa using (((hasDerivAt_id' (0:ℂ)).mul_const x).const_add a)
    have hv' : HasDerivAt (fun z : ℂ => ((0:Plane),a+z*x)) (0,x) 0 := by
      simpa using (((hasDerivAt_const (0:ℂ) (0:Plane)).hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt)
    have h := (cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv' (by simp)
    change fderiv ℂ F (0,a) (0,x) = 0 at hx
    rw [hx] at h
    have d : HasDerivAt (f 0) b (a+0*x) := by simpa using hd
    exact (mul_eq_zero.mp ((d.comp 0 hv).unique h)).resolve_left hb
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  have inv : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩
  have ne : (1 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨cd.implicitFunction ne inv, cd.implicitFunction_apply_self ne inv,
    cd.contDiffAt_implicitFunction ne inv, ?_⟩
  exact (cd.eventually_apply_implicitFunction ne inv).mono fun _ h => h.trans ha

variable {n : ℕ}

theorem regular (hn : 2 ≤ n) {a : ℂ} (ha : a ∈ (origin n).roots) :
    (origin n).derivative.eval a ≠ 0 := by
  have j := (mem_roots (origin_monic hn).ne_zero).mp ha
  intro k
  have e : (-1 : ℂ) = 0 := congrArg Prod.fst (alone (z := (-1,a)) hn
    (by rw [val,src_zero]; exact j) (by rw [Forward.slope,src_zero]; exact k))
  exact neg_ne_zero.mpr one_ne_zero e

theorem chart (hn : 2 ≤ n) {a : ℂ} (ha : a ∈ (origin n).roots) :
    ∃ φ : Plane → ℂ, φ 0 = a ∧ ContDiffAt ℂ 1 φ 0 ∧
      ∀ᶠ w in 𝓝 (0:Plane), (perturb n w).eval (φ w) = 0 := by
  have e : perturb n 0 = origin n := by simp [perturb]
  refine branches (f := fun w x => (perturb n w).eval x) ?_ ?_ ?_ (regular hn ha)
  · simp only [perturb,eval_add,eval_C,eval_mul,eval_X]
    simp only [eval_eq_sum_range]
    fun_prop
  · rw [e]; exact (mem_roots (origin_monic hn).ne_zero).mp ha
  · rw [e]; exact (origin n).hasDerivAt a

end Sharp
