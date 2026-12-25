import ArcSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial Set

theorem realArc (v : Arc ℝ) (h : v.a.eval 0 = 0 ∧ v.b.eval 0 = 0 ∧ v.d.eval 0 = 0 ∧
    (v.c.eval 0 = 0 ∨ v.c.eval 0 = 1)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), SixReal (v.point x) := by
  obtain ⟨ha,hb,hd,hc⟩ := h
  have cont (r : ℝ) : Continuous fun x => (v.point x).eval r := by
    simp only [Arc.point,F,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    fun_prop
  have e0 : ∀ᶠ x in 𝓝 (0:ℝ), 0 < (v.point x).eval (-40) := by
    refine ((cont (-40)).tendsto 0).eventually (lt_mem_nhds (show 0 < (v.point 0).eval (-40) from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e1 : ∀ᶠ x in 𝓝 (0:ℝ), (v.point x).eval (-20) < 0 := by
    refine ((cont (-20)).tendsto 0).eventually (gt_mem_nhds (show (v.point 0).eval (-20) < 0 from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e2 : ∀ᶠ x in 𝓝 (0:ℝ), 0 < (v.point x).eval (-10) := by
    refine ((cont (-10)).tendsto 0).eventually (lt_mem_nhds (show 0 < (v.point 0).eval (-10) from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e3 : ∀ᶠ x in 𝓝 (0:ℝ), (v.point x).eval (0) < 0 := by
    refine ((cont (0)).tendsto 0).eventually (gt_mem_nhds (show (v.point 0).eval (0) < 0 from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e4 : ∀ᶠ x in 𝓝 (0:ℝ), 0 < (v.point x).eval (10) := by
    refine ((cont (10)).tendsto 0).eventually (lt_mem_nhds (show 0 < (v.point 0).eval (10) from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e5 : ∀ᶠ x in 𝓝 (0:ℝ), (v.point x).eval (20) < 0 := by
    refine ((cont (20)).tendsto 0).eventually (gt_mem_nhds (show (v.point 0).eval (20) < 0 from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  have e6 : ∀ᶠ x in 𝓝 (0:ℝ), 0 < (v.point x).eval (40) := by
    refine ((cont (40)).tendsto 0).eventually (lt_mem_nhds (show 0 < (v.point 0).eval (40) from ?_))
    rcases hc with hc|hc <;> norm_num [Arc.point,F,ha,hb,hd,hc]
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [e0,e1,e2,e3,e4,e5,e6] with x h0 h1 h2 h3 h4 h5 h6
  let p := v.point x
  obtain ⟨x0,hx0,hr0⟩ := falling p (by norm_num) h0 h1
  obtain ⟨x1,hx1,hr1⟩ := rising p (by norm_num) h1 h2
  obtain ⟨x2,hx2,hr2⟩ := falling p (by norm_num) h2 h3
  obtain ⟨x3,hx3,hr3⟩ := rising p (by norm_num) h3 h4
  obtain ⟨x4,hx4,hr4⟩ := falling p (by norm_num) h4 h5
  obtain ⟨x5,hx5,hr5⟩ := rising p (by norm_num) h5 h6
  exact ⟨x0,x1,x2,x3,x4,x5,hx0.2.trans hx1.1,hx1.2.trans hx2.1,
    hx2.2.trans hx3.1,hx3.2.trans hx4.1,hx4.2.trans hx5.1,hr0,hr1,hr2,hr3,hr4,hr5⟩


theorem realFiveL : ∀ᶠ x in 𝓝[>] (0:ℝ), SixReal ((test5L ℝ).point x) :=
  realArc _ (by simp [test5L])
theorem realFiveR : ∀ᶠ x in 𝓝[>] (0:ℝ), SixReal ((test5R ℝ).point x) :=
  realArc _ (by simp [test5R])
theorem realNineL : ∀ᶠ x in 𝓝[>] (0:ℝ), SixReal ((test9L ℝ).point x) :=
  realArc _ (by simp [test9L])
theorem realNineR : ∀ᶠ x in 𝓝[>] (0:ℝ), SixReal ((test9R ℝ).point x) :=
  realArc _ (by simp [test9R])
end S4
