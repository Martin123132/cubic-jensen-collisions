import Points
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

noncomputable section
open Polynomial Set
namespace Sextic
set_option maxHeartbeats 2000000

def SixReal (p : ℝ[X]) : Prop :=
  ∃ a b c d e f : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    p.IsRoot a ∧ p.IsRoot b ∧ p.IsRoot c ∧ p.IsRoot d ∧ p.IsRoot e ∧ p.IsRoot f

lemma real_cube (x : ℝ) : ∃ l : ℝ, l^3 = x := by
  have big : |x| < (|x| + 1)^3 := by
    nlinarith [abs_nonneg x,sq_nonneg |x|,show 0 ≤ |x|^3 by positivity]
  obtain ⟨l,_,h⟩ := intermediate_value_Ioo
    (a := -(|x| + 1)) (b := |x| + 1) (by linarith [abs_nonneg x])
    (f := fun z : ℝ => z^3) (by fun_prop) (show x ∈ _ from
      ⟨by nlinarith [neg_abs_le x], by linarith [le_abs_self x]⟩)
  exact ⟨l,h⟩

lemma rising (p : ℝ[X]) {a b : ℝ} (h : a ≤ b) (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ x ∈ Ioo a b, p.IsRoot x := intermediate_value_Ioo h p.continuousOn ⟨ha,hb⟩

lemma falling (p : ℝ[X]) {a b : ℝ} (h : a ≤ b) (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ x ∈ Ioo a b, p.IsRoot x := intermediate_value_Ioo' h p.continuousOn ⟨hb,ha⟩

/-- The shift is fixed. No asymptotic choice of a sufficiently large time. -/
theorem explicit_shift {b c d : ℝ} (hb : 0 < b) (hb' : b < 16)
    (hc : -100 < c) (hc' : c < 100) (hd : -460 < d) (hd' : d < 460) :
    SixReal (F (-100) 1 b c d) := by
  let p := F (-100) 1 b c d
  have h0 : 0 < p.eval (-40) := by
    norm_num [p,F]
    linarith
  have h1 : p.eval (-20) < 0 := by
    norm_num [p,F]
    linarith
  have h2 : 0 < p.eval (-10) := by
    norm_num [p,F]
    linarith
  have h3 : p.eval (0) < 0 := by
    norm_num [p,F]
    linarith
  have h4 : 0 < p.eval (10) := by
    norm_num [p,F]
    linarith
  have h5 : p.eval (20) < 0 := by
    norm_num [p,F]
    linarith
  have h6 : 0 < p.eval (40) := by
    norm_num [p,F]
    linarith
  obtain ⟨x0,hx0,hr0⟩ := falling p (by norm_num) h0 h1
  obtain ⟨x1,hx1,hr1⟩ := rising p (by norm_num) h1 h2
  obtain ⟨x2,hx2,hr2⟩ := falling p (by norm_num) h2 h3
  obtain ⟨x3,hx3,hr3⟩ := rising p (by norm_num) h3 h4
  obtain ⟨x4,hx4,hr4⟩ := falling p (by norm_num) h4 h5
  obtain ⟨x5,hx5,hr5⟩ := rising p (by norm_num) h5 h6
  exact ⟨x0,x1,x2,x3,x4,x5,hx0.2.trans hx1.1,hx1.2.trans hx2.1,
    hx2.2.trans hx3.1,hx3.2.trans hx4.1,hx4.2.trans hx5.1,hr0,hr1,hr2,hr3,hr4,hr5⟩

end Sextic
