import WeightedLaw
import MeanShift

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

open Sextic

/-- In order: coefficients of degrees 4, 3, 2, 1, 0. The other two are
fixed (0 and 1) throughout the theorem. Chart carries the sup metric. -/
def raw (P : ℂ[X]) : Chart :=
  (P.coeff 4,P.coeff 3,P.coeff 2,P.coeff 1,P.coeff 0)

def forward (x : Chart) : Chart :=
  let (t,a,b,c,d) := x
  (15*t,40*a,45*t^2+90*b,120*a*t+144*c,15*t^3+90*b*t+40*a^2+120*d)

def inverseChart (x : Chart) : Chart :=
  let t := x.1 / 15
  let a := x.2.1 / 40
  let b := (x.2.2.1 - 45*t^2) / 90
  let c := (x.2.2.2.1 - 120*a*t) / 144
  let d := (x.2.2.2.2 - 15*t^3 - 90*b*t - 40*a^2) / 120
  (t,a,b,c,d)

theorem raw_forward (x : Chart) : raw (polynomial x) = forward x := by
  rcases x with ⟨t,a,b,c,d⟩
  simp only [raw,polynomial,F,forward,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  norm_num

theorem invert (x : Chart) : inverseChart (forward x) = x := by
  rcases x with ⟨t,a,b,c,d⟩
  simp only [forward,inverseChart,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem chart_bound (M : ℝ) :
    ∃ R : ℝ, ∀ x : Chart, ‖raw (polynomial x)‖ ≤ M → ‖x‖ ≤ R := by
  have hc : Continuous inverseChart := by unfold inverseChart; fun_prop
  obtain ⟨R,h⟩ := (isCompact_closedBall (0 : Chart) M).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨R,?_⟩
  intro x hx
  have e := h (raw (polynomial x)) (by simpa [Metric.mem_closedBall] using hx)
  rwa [raw_forward,invert] at e

theorem forward_lipschitz (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Chart, ‖x‖ ≤ R → ‖y‖ ≤ R →
      dist (raw (polynomial x)) (raw (polynomial y)) ≤ C * dist x y := by
  have hd : ContDiff ℝ 1 forward := by
    change ContDiff ℝ 1 (fun x : Chart =>
      (15*x.1,40*x.2.1,45*x.1^2+90*x.2.2.1,120*x.2.1*x.1+144*x.2.2.2.1,
        15*x.1^3+90*x.2.2.1*x.1+40*x.2.1^2+120*x.2.2.2.2))
    fun_prop
  obtain ⟨C,hC⟩ := hd.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : Chart) R) (isCompact_closedBall _ _)
  refine ⟨C,C.coe_nonneg,?_⟩
  intro x y hx hy
  rw [raw_forward,raw_forward]
  exact hC.dist_le_mul _ (by simpa [Metric.mem_closedBall] using hx)
    _ (by simpa [Metric.mem_closedBall] using hy)

def turn (s : Bool) (y : Chart) : Chart := (y.1,act s y.2)

theorem turn_norm (s : Bool) (y : Chart) : ‖turn s y‖ = ‖y‖ := by
  cases s <;> simp [turn,act,mirror,Prod.norm_def]

theorem bounded_chart (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Chart, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ∃ s, dist x (turn s y) ≤ K * timeDist (polynomial x) (polynomial y) := by
  obtain ⟨C,hC,h⟩ := bounded_slice R
  refine ⟨max 1 (C*2),zero_le_one.trans (le_max_left ..),?_⟩
  intro x y hx hy
  rw [Prod.norm_def] at hx hy
  obtain ⟨s,b⟩ := h x.2 y.2 (max_le_iff.mp hx).2 (max_le_iff.mp hy).2
  obtain ⟨ht,ht₁,ht₂⟩ := heat_restore x y
  refine ⟨s,?_⟩
  rw [Prod.dist_eq]
  apply max_le
  · exact ht₁.trans (le_mul_of_one_le_left ht (le_max_left ..))
  · apply b.trans
    calc
      _ ≤ C * (2 * timeDist (polynomial x) (polynomial y)) :=
        mul_le_mul_of_nonneg_left ht₂ hC
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) ht

def sourceDist (P Q : ℂ[X]) : ℝ :=
  min (dist (raw P) (raw Q)) (dist (raw P) (raw (Q.comp (-X))))

theorem source_le (x y : Chart) (s : Bool) :
    sourceDist (polynomial x) (polynomial y) ≤
      dist (raw (polynomial x)) (raw (polynomial (turn s y))) := by
  cases s
  · exact min_le_left ..
  · apply (min_le_right _ _).trans_eq
    unfold polynomial
    rw [Sextic.flip]
    rfl

/-- T1, equation (1). No root labelling, simplicity or reality hypothesis. -/
theorem global_timing (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P Q : ℂ[X], Sext P → Sext Q → ‖raw P‖ ≤ M → ‖raw Q‖ ≤ M →
      sourceDist P Q ≤ K * timeDist P Q := by
  obtain ⟨R,hR⟩ := chart_bound M
  obtain ⟨C,hC,h⟩ := forward_lipschitz R
  obtain ⟨K,hK,b⟩ := bounded_chart R
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro P Q hp hq hp' hq'
  obtain ⟨t,a,c,d,e,rfl⟩ := exists_F hp
  obtain ⟨u,A,B,E,D,rfl⟩ := exists_F hq
  let x : Chart := (t,a,c,d,e)
  let y : Chart := (u,A,B,E,D)
  have hx := hR x hp'
  have hy := hR y hq'
  obtain ⟨s,hs⟩ := b x y hx hy
  apply (source_le x y s).trans
  apply (h x (turn s y) hx (by rwa [turn_norm])).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hC

end Global
end Timing
