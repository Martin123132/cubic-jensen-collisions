import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000


/-- A vertical divided difference valid even at equal arguments. -/
def Good (f : ℂ → ℂ → ℂ) : Prop :=
  ContDiff ℂ 1 (fun x : ℂ × ℂ => f x.1 x.2) ∧
    ∃ d : ℂ → ℂ → ℂ → ℂ,
      Continuous (fun x : ℂ × ℂ × ℂ => d x.1 x.2.1 x.2.2) ∧
      (∀ h u v, f h u - f h v = (u - v) * d h u v) ∧
      (∀ h z, HasDerivAt (f h) (d h z z) z)

namespace Good
variable {f g : ℂ → ℂ → ℂ}

theorem const (a : ℂ) : Good (fun _ _ => a) :=
  ⟨contDiff_const, fun _ _ _ => 0, continuous_const, by simp, fun _ _ => hasDerivAt_const _ _⟩

theorem par : Good (fun h _ => h) :=
  ⟨contDiff_fst, fun _ _ _ => 0, continuous_const, by simp, fun _ _ => hasDerivAt_const _ _⟩

theorem arg : Good (fun _ x => x) :=
  ⟨contDiff_snd, fun _ _ _ => 1, continuous_const, by simp, fun _ _ => hasDerivAt_id' _⟩

theorem add (hf : Good f) (hg : Good g) : Good (fun h z => f h z + g h z) := by
  obtain ⟨cf,d,cd,ed,hd⟩ := hf
  obtain ⟨cg,e,ce,ee,he⟩ := hg
  refine ⟨cf.add cg,fun h u v => d h u v + e h u v,cd.add ce,?_,
    fun h z => (hd h z).add (he h z)⟩
  intro h u v
  rw [mul_add,← ed,← ee]
  ring

theorem mul (hf : Good f) (hg : Good g) : Good (fun h z => f h z * g h z) := by
  obtain ⟨cf,d,cd,ed,hd⟩ := hf
  obtain ⟨cg,e,ce,ee,he⟩ := hg
  refine ⟨cf.mul cg,fun h u v => d h u v * g h u + f h v * e h u v,?_,?_,
    fun h z => (hd h z).mul (he h z)⟩
  · exact (cd.mul (cg.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).add
      ((cf.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul ce)
  intro h u v
  rw [mul_add, ← mul_assoc, ← ed, mul_left_comm, ← ee]
  ring

theorem pow (hf : Good f) (n : ℕ) : Good (fun h z => f h z ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem neg (hf : Good f) : Good (fun h z => - f h z) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Good f) (hg : Good g) : Good (fun h z => f h z - g h z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Good

theorem implicit_root {f : ℂ → ℂ → ℂ} {a b : ℂ}
    (cf : ContDiff ℂ 1 (fun x : ℂ × ℂ => f x.1 x.2))
    (ha : f 0 a = 0) (hd : HasDerivAt (f 0) b a) (hb : b ≠ 0) :
    ∃ z : ℂ → ℂ, z 0 = a ∧ ContDiffAt ℂ 1 z 0 ∧ ∀ᶠ h in 𝓝 0, f h (z h) = 0 := by
  let F : ℂ × ℂ → ℂ := fun x => f x.1 x.2
  have cd : ContDiffAt ℂ 1 F (0,a) := cf.contDiffAt
  let L := fderiv ℂ F (0,a) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have hi : Function.Injective L.toLinearMap := by
    suffices hin : ∀ x, L x = 0 → x = 0 by
      intro x y e
      apply sub_eq_zero.mp
      apply hin
      rw [map_sub]; exact sub_eq_zero.mpr e
    intro x hx
    have hv : HasDerivAt (fun z : ℂ => a+z*x) x 0 := by
      simpa using (((hasDerivAt_id' (0:ℂ)).mul_const x).const_add a)
    have hv' : HasDerivAt (fun z : ℂ => ((0:ℂ),a+z*x)) (0,x) 0 := by
      simpa using (((hasDerivAt_const (0:ℂ) (0:ℂ)).hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt)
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

/-- The leading odd change is measured with h first, then -h. -/
theorem signed_root {f g : ℂ → ℂ → ℂ} {a b : ℂ} {k : ℕ}
    (hf : Good f) (hg : Good g)
    (odd : ∀ h z, f h z - f (-h) z = 2 * h^k * g h z)
    (ha : f 0 a = 0) (hd : HasDerivAt (f 0) b a) (hb : b ≠ 0) :
    ∃ z : ℂ → ℂ, z 0 = a ∧ ContDiffAt ℂ 1 z 0 ∧
      (∀ᶠ h in 𝓝 0, f h (z h) = 0) ∧
      Tendsto (fun h => (z h - z (-h)) / h^k) (𝓝[≠] 0) (𝓝 (-2*g 0 a / b)) := by
  obtain ⟨cf,d,cd,ed,dd⟩ := hf
  obtain ⟨z,hz,cz,sol⟩ := implicit_root cf ha hd hb
  refine ⟨z,hz,cz,sol,?_⟩
  have tn : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0)).neg
  have tz : Tendsto z (𝓝 0) (𝓝 a) := by simpa only [hz] using cz.continuousAt.tendsto
  have td : Tendsto (fun h => d h (z h) (z (-h))) (𝓝 0) (𝓝 b) := by
    rw [← (dd 0 a).unique hd]
    exact (cd.tendsto (0,a,a)).comp (tendsto_id.prodMk_nhds (tz.prodMk_nhds (tz.comp tn)))
  have tg : Tendsto (fun h => g h (z (-h))) (𝓝 0) (𝓝 (g 0 a)) :=
    (hg.1.continuous.tendsto (0,a)).comp (tendsto_id.prodMk_nhds (tz.comp tn))
  apply (((tendsto_const_nhds.mul tg).div td hb).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, (sol.and ((tn.eventually sol).and
    (td.eventually_ne hb))).filter_mono nhdsWithin_le_nhds] with h hh H
  have hn : h ≠ 0 := hh
  have hd' : d h (z h) (z (-h)) ≠ 0 := H.2.2
  have e := ed h (z h) (z (-h))
  have o := odd h (z (-h))
  rw [H.1] at e
  rw [H.2.1] at o
  rw [Pi.div_apply, div_eq_div_iff hd' (pow_ne_zero k hn),← e]
  linear_combination o

end Positions
