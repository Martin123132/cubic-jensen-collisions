import Spectra
import ContactBall

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem extend_zero {f g : ℂ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ z, z ≠ 0 → f z = g z) : f 0 = g 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℂ)ᶜ)))
    ((cg.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz using h z hz

theorem order_le {f g : ℂ → ℂ} {i j : ℕ} (cf : Continuous f) (cg : Continuous g)
    (nf : f 0 ≠ 0) (e : ∀ z : ℂ, z ≠ 0 → z^i*f z = z^j*g z) : j ≤ i := by
  by_contra! lt
  have h : f 0 = (0:ℂ)^(j-i)*g 0 := by
    refine extend_zero cf (g := fun z => z^(j-i)*g z) (by fun_prop) ?_
    intro z nz
    apply mul_left_cancel₀ (pow_ne_zero i nz)
    rw [e z nz,← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]
  exact nf (by simpa [zero_pow (Nat.sub_pos_of_lt lt).ne'] using h)

theorem equal_orders {f g : ℂ → ℂ} {i j : ℕ} (cf : Continuous f) (cg : Continuous g)
    (nf : f 0 ≠ 0) (ng : g 0 ≠ 0)
    (e : ∀ z : ℂ, z ≠ 0 → z^i*f z = z^j*g z) : i = j ∧ f 0 = g 0 := by
  have eq := le_antisymm (order_le cg cf ng (fun z h => (e z h).symm)) (order_le cf cg nf e)
  subst i
  exact ⟨rfl,extend_zero cf cg fun z hz => mul_left_cancel₀ (pow_ne_zero j hz) (e z hz)⟩

def lead (n : ℕ) : ℂ := (spec (0:Tuple n)).eval 1

theorem lead_ne (hn : 2 ≤ n) : lead n ≠ 0 := by
  intro h
  obtain ⟨x,j,k⟩ := extract (by omega : 0 < n) h
  have e := congrArg Prod.fst (alone hn j k)
  exact (one_ne_zero : (1:ℂ) ≠ 0) e

theorem spec_ne (hn : 2 ≤ n) (u : Tuple n) : spec u ≠ 0 := by
  intro h
  have e : (spec ((0:ℂ) • u)).eval 1 = 0 := by
    refine extend_zero (f := fun c : ℂ => (spec (c • u)).eval 1) (g := fun _ => 0)
      ((continuous_spec 1).comp (continuous_id.smul continuous_const)) continuous_const ?_
    intro c hc
    have a := spec_scale (by omega : 0 < n) u hc (c^2)⁻¹
    rwa [mul_inv_cancel₀ (pow_ne_zero _ hc),h,eval_zero,mul_zero] at a
  rw [zero_smul] at e
  exact lead_ne hn e

def tip (P : ℂ[X]) (c : ℂ) := (P.scaleRoots (c^2)).eval 1

theorem cont_tip (P : ℂ[X]) : Continuous (tip P) := by
  unfold tip
  simp only [eval_eq_sum_range,natDegree_scaleRoots,coeff_scaleRoots]
  fun_prop

theorem tip_zero (P : ℂ[X]) : tip P 0 = P.leadingCoeff := by
  simp [tip,scaleRoots_zero,smul_eq_C_mul]

/-- Both the degree and the (signed) leading coefficient follow from
the same punctured scaling identity, evaluated at the collapsed source. -/
theorem top_time (hn : 2 ≤ n) (u : Tuple n) :
    (spec u).natDegree = count n ∧ (spec u).leadingCoeff = lead n := by
  let f := fun c : ℂ => (spec (c • u)).eval 1
  have cf : Continuous f := (continuous_spec 1).comp (continuous_id.smul continuous_const)
  have nf : f 0 ≠ 0 := by simpa [f,lead] using lead_ne hn
  have nt : tip (spec u) 0 ≠ 0 := by rw [tip_zero]; exact leadingCoeff_ne_zero.mpr (spec_ne hn u)
  have e (c : ℂ) (hc : c ≠ 0) :
      c^(2*(spec u).natDegree)*f c = c^(n*(n-1))*tip (spec u) c := by
    have a := spec_scale (by omega : 0 < n) u hc (c^2)⁻¹
    have b := scaleRoots_eval_mul (spec u) (c^2)⁻¹ (c^2)
    rw [mul_inv_cancel₀ (pow_ne_zero _ hc)] at a b
    rw [show f c = _ from a,tip,b,pow_mul,mul_left_comm]
  obtain ⟨hd,hl⟩ := equal_orders cf (cont_tip _) nf nt e
  refine ⟨?_,?_⟩
  · rw [count,← hd]; omega
  · simpa [f,lead,tip_zero] using hl.symm

end Forward
