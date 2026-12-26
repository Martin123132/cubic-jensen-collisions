import Pivot

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- A compact minimum cannot be trapped on a regular spatial branch.
The second extremum chooses the largest time modulus among all minimizers. -/
theorem force_zero (f g : ℂ × ℂ → ℂ)
    (hf : ContDiff ℂ 1 f) (hg : ContDiff ℂ 1 g)
    (reg : ∀ u : ℂ × ℂ, f u = 0 → g u ≠ 0 →
      ∃ b : ℂ, HasDerivAt (fun z => f (u.1,z)) b u.2 ∧ b ≠ 0)
    (w : ℂ × ℂ) (hw : ‖w‖ ≤ 1) (fw : f w = 0)
    (edge : ∀ u, ‖u‖ = 1 → f u = 0 → ‖g w‖ < ‖g u‖) :
    ∃ u, ‖u‖ ≤ 1 ∧ f u = 0 ∧ g u = 0 := by
  let S := closedBall (0 : ℂ × ℂ) 1 ∩ {u | f u = 0}
  have cs : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq hf.continuous continuous_const)
  have sw : w ∈ S := ⟨by simpa using hw,fw⟩
  obtain ⟨v,hv,mv⟩ := cs.exists_isMinOn ⟨w,sw⟩ hg.continuous.norm.continuousOn
  have ck : IsCompact (S ∩ {u | ‖g u‖ = ‖g v‖}) :=
    cs.inter_right (isClosed_eq hg.continuous.norm continuous_const)
  obtain ⟨u,⟨su,eu⟩,mu⟩ := ck.exists_isMaxOn ⟨v,hv,rfl⟩
    (continuous_fst.norm.continuousOn)
  change ‖g u‖ = ‖g v‖ at eu
  have fu : f u = 0 := su.2
  have lu : ‖u‖ ≤ 1 := by simpa using su.1
  refine ⟨u,lu,fu,?_⟩
  by_contra gu
  have iu : ‖u‖ < 1 := lu.lt_of_ne fun e =>
    (edge u e fu).not_ge (eu.trans_le (mv sw))
  obtain ⟨b,hd,nb⟩ := reg u fu gu
  obtain ⟨z,z0,cz,ez⟩ := implicit_root (f := fun h x => f (u.1+h,x))
    (hf.comp (by fun_prop : ContDiff ℂ 1 (fun y : ℂ × ℂ => (u.1+y.1,y.2))))
    (by simpa using fu) (by simpa using hd) nb
  let path := fun h : ℂ => (u.1+h,z h)
  have p0 : path 0 = u := by simp [path,z0]
  have cp : ContDiffAt ℂ 1 path 0 := (contDiffAt_const.add contDiffAt_id).prodMk cz
  have inside : ∀ᶠ h in 𝓝 (0 : ℂ), path h ∈ S := by
    filter_upwards [cp.continuousAt.norm.eventually (gt_mem_nhds (by rwa [p0] : ‖path 0‖ < 1)),ez]
      with h hn he using ⟨by simpa using hn.le,he⟩
  have lo : IsLocalMin (norm ∘ (g ∘ path)) 0 := by
    filter_upwards [inside] with h hh
    change ‖g (path 0)‖ ≤ ‖g (path h)‖
    rw [p0,eu]
    exact mv hh
  have cd : ContDiffAt ℂ 1 (g ∘ path) 0 := hg.contDiffAt.comp _ cp
  have eq := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    ((cd.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)) lo).resolve_right (by simpa [p0] using gu)
  have hi : IsLocalMax (norm ∘ fun h : ℂ => u.1+h) 0 := by
    filter_upwards [inside,eq] with h hh he
    have eg : g (path h) = g u := by simpa only [Function.comp_apply,p0] using he
    have hm : ‖(path h).1‖ ≤ ‖u.1‖ := mu (show path h ∈ S ∩ {y | ‖g y‖ = ‖g v‖} from
      ⟨hh,by simp only [Set.mem_ofPred_eq,eg,eu]⟩)
    simpa [path] using hm
  have ec := Complex.eventually_eq_of_isLocalMax_norm (f := fun h : ℂ => u.1+h)
    (Eventually.of_forall (fun h => by fun_prop)) hi
  obtain ⟨h,ne,eh⟩ := ((show ∀ᶠ h in 𝓝[≠] (0:ℂ), h ≠ 0 from self_mem_nhdsWithin).and
    (ec.filter_mono nhdsWithin_le_nhds)).exists
  exact ne (add_left_cancel eh)

end Nearby
