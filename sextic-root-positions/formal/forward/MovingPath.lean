import NearTime
import MatchingLaw

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

open Inverse
variable {n : ℕ}

def canonical (u : Tuple n) := C (lead n)⁻¹ * spec u

theorem canonical_monic (hn : 2 ≤ n) (u : Tuple n) : (canonical u).Monic := by
  rw [canonical,← (top_time hn u).2,mul_comm]
  exact monic_mul_leadingCoeff_inv (spec_ne hn u)

theorem canonical_roots (hn : 2 ≤ n) (u : Tuple n) : (canonical u).roots = (spec u).roots :=
  roots_C_mul _ (inv_ne_zero (lead_ne hn))

theorem canonical_degree (hn : 2 ≤ n) (u : Tuple n) : (canonical u).natDegree = count n := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots,canonical_roots hn,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(top_time hn u).1]

def start : Segment := ⟨0,le_rfl,zero_le_one⟩
def finish : Segment := ⟨1,zero_le_one,le_rfl⟩
def glide (u v : Tuple n) (s : Segment) := u + (s.val : ℝ) • (v-u)

theorem glide_start (u v : Tuple n) : glide u v start = u := by simp [glide,start]
theorem glide_finish (u v : Tuple n) : glide u v finish = v := by simp [glide,finish]

theorem glide_ball {R : ℝ} {u v : Tuple n} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (s : Segment) : ‖glide u v s‖ ≤ R := by
  have e : glide u v s = (1-s.val) • u + s.val • v := by
    rw [glide,sub_smul,one_smul,smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr s.property.2),abs_of_nonneg s.property.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr s.property.2))
    (mul_le_mul_of_nonneg_left hv s.property.1)).trans_eq (by ring)

theorem glide_dist (u v : Tuple n) (s : Segment) : dist u (glide u v s) ≤ dist u v := by
  rw [dist_comm u (glide _ _ _),glide,dist_eq_norm_sub,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg s.property.1,dist_comm,dist_eq_norm_sub]
  exact mul_le_of_le_one_left (norm_nonneg _) s.property.2

/-- Propagate the fixed cover over the entire path of moving spatial roots,
rather than matching only the supports of the two endpoint spectra. -/
theorem tuple_bound_time (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℝ) (u v : Tuple n), 0 ≤ R → ‖u‖ ≤ R → ‖v‖ ≤ R →
      bottleneck (spec u).roots (spec v).roots ≤
        K * R^((2:ℝ)-exponent n) * dist u v ^ exponent n := by
  obtain ⟨B,hb,cover⟩ := global_cover hn
  refine ⟨2*(count n:ℝ)*B,by positivity,?_⟩
  intro R u v hr hu hv
  let P := fun s : Segment => canonical (glide u v s)
  let r := B * R^((2:ℝ)-exponent n) * dist u v ^ exponent n
  have hc (z : ℂ) : Continuous (fun s => (P s).eval z) := by
    simp only [P,canonical,eval_mul,eval_C]
    exact continuous_const.mul ((continuous_spec z).comp
      (show Continuous (glide u v) by unfold glide; fun_prop))
  have near (s : Segment) (t : ℂ) (ht : t ∈ (P s).roots) :
      ∃ q ∈ (P start).roots, dist t q ≤ r := by
    simp only [P,canonical_roots hn] at ht
    obtain ⟨q,hq,h⟩ := cover R _ _ hr hu (glide_ball hu hv s) t ht
    refine ⟨q,?_,h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (glide_dist u v s) (by unfold exponent; positivity))
      (by positivity))⟩
    simpa only [P,glide_start,canonical_roots hn] using hq
  have bound := matching_law (P := P) (n := count n) start finish
    (fun _ => canonical_monic hn _) (fun _ => canonical_degree hn _) hc
    (show 0 ≤ r by unfold r; positivity) near
  simpa only [P,glide_start,glide_finish,canonical_roots hn,r,mul_assoc] using bound

end Forward
