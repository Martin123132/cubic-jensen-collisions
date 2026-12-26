import FixedSlice
import CouplingScale
import FamilyLaw

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def time (p q : ℂ[X]) : ℝ := bottleneck (events p) (events q)

theorem time_scale {p q : ℂ[X]} (hp : Sext p) (hq : Sext q) {r : ℂ} (hr : r ≠ 0) :
    time (p.scaleRoots r) (q.scaleRoots r) = ‖r‖^2 * time p q := by
  rw [time,time,event_scale hp hr,event_scale hq hr,
    cost_scale ((event_card hp).trans (event_card hq).symm) (pow_ne_zero 2 hr),norm_pow]

def D (h : ℝ) := space (lift (source h)) (lift (source (-h)))
def T (h : ℝ) := time (lift (source h)) (lift (source (-h)))

theorem factor_norm (h : ℝ) : ‖(factor h : ℂ)‖ = factor h := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (factor_pos h)]

theorem factor_ne (h : ℝ) : (factor h : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (factor_pos _).ne'

theorem D_eq (h : ℝ) : D h = factor h * rootCost (h:ℂ) := by
  rw [D,lift_source,lift_other,space_scale
    ((centred _).2.1.trans (centred _).2.1.symm) (factor_ne h),factor_norm]
  rfl

theorem T_eq (h : ℝ) : T h = factor h ^ 2 * timingCost (h:ℂ) := by
  rw [T,lift_source,lift_other,time_scale (centred _) (centred _) (factor_ne h),factor_norm]
  rfl

theorem approach :
    Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < h from hh))

theorem unit_radius :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ x ∈ (Q z).roots, ‖x‖ ≤ 5/6 := by
  obtain ⟨f⟩ := five_real
  have cluster_bound : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, ‖f.input z (some i)‖ < 5/6 := by
    apply eventually_all.mpr
    intro i
    apply ((f.cont (some i)).tendsto 0).norm.eventually (gt_mem_nhds _)
    norm_num [Five.input,norm_div]
  filter_upwards [f.separated,cluster_bound.filter_mono nhdsWithin_le_nhds] with z inj b
  have degree : (Q z).natDegree = Fintype.card (Option (Fin 5)) := by
    rw [(centred z).2.1]; simp
  rw [← (full_list _ degree inj (f.mem_input z)).1]
  intro x hx
  obtain ⟨i,rfl⟩ := list_mem.mp hx
  cases i with
  | some i => exact (b i).le
  | none => norm_num [Five.input,norm_div]

theorem radius_five {h : ℝ} {z : ℂ} (b : ∀ x ∈ (Q z).roots, ‖x‖ ≤ 5/6) :
    ∀ x ∈ ((Q z).scaleRoots (factor h : ℂ)).roots, ‖x‖ ≤ 5 := by
  rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (factor_ne h))]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  rw [norm_mul,factor_norm]
  exact le_trans (mul_le_mul (factor_le h) (b y hy) (norm_nonneg _) (by norm_num))
    (by norm_num)

end Slice
