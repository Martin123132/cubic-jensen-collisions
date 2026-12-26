import HeatWeight
import FiveReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- The same positive spatial scale is used on both sides. -/
def factor (h : ℝ) := 6 / Real.sqrt (1 + 12*h^2)

theorem factor_pos (h : ℝ) : 0 < factor h := by unfold factor; positivity

theorem factor_even (h : ℝ) : factor (-h) = factor h := by simp [factor]

theorem factor_sq (h : ℝ) : (factor h)^2 = 36/(1+12*h^2) := by
  rw [factor,div_pow,Real.sq_sqrt (by positivity)]
  norm_num

theorem factor_le (h : ℝ) : factor h ≤ 6 := by
  apply (sq_le_sq₀ (factor_pos h).le (by norm_num : (0:ℝ) ≤ 6)).mp
  rw [factor_sq,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg h]

theorem factor_zero : factor 0 = 6 := by norm_num [factor]

theorem factor_limit : Tendsto factor (𝓝[>] 0) (𝓝 6) := by
  have c : ContinuousAt factor 0 := by
    unfold factor
    exact continuousAt_const.div (by fun_prop) (by norm_num)
  simpa only [factor_zero] using c.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

def source (h : ℝ) : ℝ[X] := (Q h).scaleRoots (factor h)
def lift (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

theorem source_sext (h : ℝ) : Sext (source h) :=
  scale_sext (centred h) _

theorem b_two (h : ℝ) : (source h).coeff 4 = -15 := by
  rw [source,coeff_scaleRoots,common,(centred h).2.1]
  change (-5/12-5*h^2) * (factor h)^2 = -15
  rw [factor_sq]
  have hp : 0 < 1+12*h^2 := by positivity
  field_simp
  ring

theorem scale_real {p : ℝ[X]} (hp : SixReal p) {r : ℝ} (hr : 0 < r) :
    SixReal (p.scaleRoots r) := by
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,ha,hb,hc,hd,he,hf⟩ := hp
  have z (x : ℝ) (hx : p.IsRoot x) : (p.scaleRoots r).IsRoot (r*x) := by
    rw [IsRoot.def,scaleRoots_eval_mul,show p.eval x = 0 from hx,mul_zero]
  exact ⟨r*a,r*b,r*c,r*d,r*e,r*f,mul_lt_mul_of_pos_left ab hr,
    mul_lt_mul_of_pos_left bc hr,mul_lt_mul_of_pos_left cd hr,
    mul_lt_mul_of_pos_left de hr,mul_lt_mul_of_pos_left ef hr,
    z a ha,z b hb,z c hc,z d hd,z e he,z f hf⟩

theorem real_pair {h : ℝ} (hp : 0 < h) (hs : h < 1/3) :
    SixReal (source h) ∧ SixReal (source (-h)) := by
  obtain ⟨f⟩ := five_real
  obtain ⟨a,b⟩ := f.real_pair hp hs
  exact ⟨scale_real a (factor_pos _),scale_real b (factor_pos _)⟩

theorem lift_Q (h : ℝ) : lift (Q h) = Q (h:ℂ) := by
  simp [lift,Q,F,shift,a3,b4,c5,d6]

theorem lift_source (h : ℝ) :
    lift (source h) = (Q (h:ℂ)).scaleRoots (factor h : ℂ) := by
  have nz : Complex.ofRealHom (Q h).leadingCoeff ≠ 0 := by
    rw [(centred h).1.leadingCoeff,map_one]; exact one_ne_zero
  rw [source,lift,map_scaleRoots _ _ _ nz]
  exact congrArg (fun p : ℂ[X] => p.scaleRoots (factor h : ℂ)) (lift_Q h)

theorem lift_other (h : ℝ) :
    lift (source (-h)) = (Q (-(h:ℂ))).scaleRoots (factor h : ℂ) := by
  rw [lift_source,Complex.ofReal_neg,factor_even]

end Slice
