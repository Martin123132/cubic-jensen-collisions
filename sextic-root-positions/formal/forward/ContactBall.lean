import JetSmooth

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem at_origin (z : Plane) :
    val (0 : Tuple n) z = J n z ∧ slope (0 : Tuple n) z = K n z := by
  have e (x : ℂ) : val (0 : Tuple n) (z.1,x) = J n (z.1,x) := by
    rw [val,src_zero,heat,natDegree_X_pow]
    exact mono_eval _ _ _ le_rfl
  refine ⟨e z.2,?_⟩
  have h := jet n z.1 z.2
  rw [← funext e] at h
  exact ((heat z.1 (src (0:Tuple n))).hasDerivAt z.2).unique h

theorem alone (hn : 2 ≤ n) {z : Plane}
    (a : val (0 : Tuple n) z = 0) (b : slope (0 : Tuple n) z = 0) : z = 0 :=
  isolated hn ((at_origin z).1.symm.trans a) ((at_origin z).2.symm.trans b)

theorem free_sphere (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Tuple n, ‖u‖ < δ →
      ∀ z : Plane, ‖z‖ = 1 → val u z = 0 → slope u z ≠ 0 := by
  let P := fun v : Tuple n × Plane =>
    val v.1 v.2 ≠ 0 ∨ slope v.1 v.2 ≠ 0
  have ho : IsOpen {v | P v} := IsOpen.union
    (isOpen_ne_fun smooth_val.continuous continuous_const)
    (isOpen_ne_fun smooth_slope.continuous continuous_const)
  have ev := Nearby.tube (isCompact_sphere 0 1) (0:Tuple n) ho (by
    intro z hz
    change val (0 : Tuple n) z ≠ 0 ∨ slope (0 : Tuple n) z ≠ 0
    by_contra! h
    simp [alone hn h.1 h.2] at hz)
  obtain ⟨δ,hδ,e⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨δ,hδ,fun u hu z hz hj =>
    (show val u z ≠ 0 ∨ slope u z ≠ 0 from e
      (show u ∈ ball 0 δ by simpa using hu) z (by simpa using hz)).resolve_left (not_not.mpr hj)⟩

def gauge (z : Plane) : ℝ := max (Real.sqrt ‖z.1‖) ‖z.2‖

theorem norm_zoom (z : Plane) (hp : 0 < gauge z) :
    ‖zoom ((gauge z:ℂ)⁻¹) z‖ = 1 := by
  let r := gauge z
  have ht : Real.sqrt ‖z.1‖ ≤ r := le_max_left _ _
  have hx : ‖z.2‖ ≤ r := le_max_right _ _
  have t : ‖z.1‖ ≤ r^2 := (Real.sqrt_le_iff.mp ht).2
  change ‖zoom ((r:ℂ)⁻¹) z‖ = 1
  simp only [zoom,Prod.norm_def,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < r from hp),inv_pow]
  rw [max_eq_iff]
  have a := (inv_mul_le_iff₀ (pow_pos hp 2)).mpr (by rwa [mul_one] : ‖z.1‖ ≤ r^2*1)
  have b := (inv_mul_le_iff₀ hp).mpr (by rwa [mul_one] : ‖z.2‖ ≤ r*1)
  rcases max_choice (Real.sqrt ‖z.1‖) ‖z.2‖ with ht|hx
  · left
    have e : r^2 = ‖z.1‖ := by rw [show r = _ from ht,Real.sq_sqrt (norm_nonneg _)]
    rw [← e,inv_mul_cancel₀ (pow_pos hp 2).ne']
    exact ⟨rfl,b⟩
  · right
    rw [← show r = ‖z.2‖ from hx, inv_mul_cancel₀ hp.ne']
    exact ⟨rfl,a⟩

/-- On the unit spatial ball, every contact, not just some chosen one,
lies in a single compact set in the two complex coordinates. -/
theorem all_contacts (hn : 2 ≤ n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u : Tuple n, ‖u‖ ≤ 1 → ∀ z : Plane,
      val u z = 0 → slope u z = 0 → ‖z‖ ≤ B := by
  obtain ⟨δ,hδ,e⟩ := free_sphere hn
  refine ⟨max 1 (max (δ⁻¹^2) δ⁻¹),le_max_left _ _,?_⟩
  intro u hu z hj hk
  have bound : gauge z ≤ δ⁻¹ := by
    by_contra! gt
    have hp : 0 < gauge z := (inv_pos.mpr hδ).trans gt
    let c : ℂ := (gauge z : ℂ)⁻¹
    have ne : c ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
    have small : ‖c • u‖ < δ := by
      rw [norm_smul,show ‖c‖ = (gauge z)⁻¹ by simp [c,abs_of_pos hp]]
      exact (mul_le_of_le_one_right (inv_nonneg.mpr hp.le) hu).trans_lt
        ((inv_lt_comm₀ hp hδ).mpr gt)
    apply e _ small _ (norm_zoom z hp)
    · rw [val_scale,hj,mul_zero]
    · rw [slope_scale (by omega) u ne,hk,mul_zero]
  obtain ⟨a,b⟩ := max_le_iff.mp bound
  exact le_trans (max_le_max (Real.sqrt_le_iff.mp a).2 b) (le_max_right _ _)

end Forward
