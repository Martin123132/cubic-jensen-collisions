import ContactBall

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem linear_price (hn : 2 ≤ n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Tuple n, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ z : Plane,
      val v z = 0 → slope v z = 0 →
      max ‖val u z‖ ‖slope u z‖ ≤ L * dist u v := by
  obtain ⟨B,hb,h⟩ := all_contacts hn
  let pair := fun w : Tuple n × Plane => (val w.1 w.2,slope w.1 w.2)
  have cd : ContDiff ℝ 1 pair := (smooth_val.prodMk smooth_slope).restrict_scalars ℝ
  obtain ⟨L,hl⟩ := cd.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall 0 B) (isCompact_closedBall _ _)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro u v bu bv z j k
  have bz := h v bv z j k
  have inside (x : Tuple n) (hx : ‖x‖ ≤ 1) : (x,z) ∈ closedBall (0 : Tuple n × Plane) B := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (hx.trans hb) bz
  have he := hl.dist_le_mul _ (inside u bu) _ (inside v bv)
  have zz : pair (v,z) = 0 := Prod.ext j k
  rw [zz,dist_zero_right,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
  exact he

def exponent (n : ℕ) : ℝ := 2/(n:ℝ)

theorem power_price {L : ℝ} (hl : 0 ≤ L) (hn : 2 ≤ n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y d : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ d → d ≤ 2 →
      max x y ≤ L*d → max (x^exponent n) (y^exponent (n-1)) ≤ D*d^exponent n := by
  let a := exponent n
  let b := exponent (n-1)
  have pa : 0 < a := div_pos (by norm_num) (by exact_mod_cast (by omega : 0 < n))
  have ab : a < b := by
    apply div_lt_div_of_pos_left (by norm_num)
    · exact_mod_cast (by omega : 0 < n-1)
    · exact_mod_cast (by omega : n-1 < n)
  have pb := pa.trans ab
  refine ⟨max (L^a) (L^b*2^(b-a)), le_trans (Real.rpow_nonneg hl _) (le_max_left _ _),?_⟩
  intro x y d nx ny nd bd e
  obtain ⟨hx,hy⟩ := max_le_iff.mp e
  refine max_le ?_ ?_
  · refine (Real.rpow_le_rpow nx hx pa.le).trans ?_
    rw [Real.mul_rpow hl nd]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg nd _)
  · refine (Real.rpow_le_rpow ny hy pb.le).trans ?_
    change (L*d)^b ≤ _
    rw [Real.mul_rpow hl nd,show d^b = d^(b-a)*d^a by
      rw [← Real.rpow_add_of_nonneg nd (sub_nonneg.mpr ab.le) pa.le,sub_add_cancel],← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow nd bd (sub_nonneg.mpr ab.le))
        (Real.rpow_nonneg hl _)).trans (le_max_right _ _)) (Real.rpow_nonneg nd _)

end Forward
