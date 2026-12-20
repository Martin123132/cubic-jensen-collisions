import TripleHeat
import Quartic

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

/-- No continuity of a choice of cube root away from zero is used. -/
def cover (s : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq s (show 0 < 3 by decide))

theorem cover_cube (s : ℂ) : cover s ^ 3 = s :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq s (show 0 < 3 by decide))

theorem cover_ne {s : ℂ} (h : s ≠ 0) : cover s ≠ 0 := by
  intro he
  exact h (by rw [← cover_cube s,he]; norm_num)

theorem cover_lim : Tendsto cover (𝓝[≠] 0) (𝓝[≠] 0) := by
  intro S hS
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨ε^3,pow_pos he _,fun s hs => hsub ⟨?_,cover_ne hs.2⟩⟩
  have hn : ‖s‖ < ε^3 := by simpa [Metric.mem_ball] using hs.1
  change dist (cover s) 0 < ε
  rw [dist_zero_right]
  by_contra! h
  have e := pow_le_pow_left₀ he.le h 3
  rw [← norm_pow,cover_cube] at e
  exact hn.not_ge e

def root (v : ℂ) (f : ℂ → ℂ) (s : ℂ) := loc v 2 f (cover s)

def radius (r : ℂ) := ‖coeff r‖ ^ (1/3:ℝ)

variable {m : ℕ} {v r a : ℂ} {f g h : ℂ → ℂ}

theorem Track.limits (hf : Track m v r a f) :
    Tendsto (fun s => (root v f s - v)^3 / s^2) (𝓝[≠] 0) (𝓝 (coeff r)) ∧
    Tendsto (fun s => ‖root v f s - v‖ / ‖s‖ ^ (2/3:ℝ)) (𝓝[≠] 0) (𝓝 (radius r)) := by
  have ht := (hf.analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp cover_lim
  constructor
  · rw [← hf.cube]
    apply (ht.pow 3).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ 0 := hs
    change f (cover s) ^ 3 = (loc v 2 f (cover s) - v)^3 / s^2
    rw [loc,add_sub_cancel_left,mul_pow,← pow_mul,show 2*3 = 3*2 by rfl,pow_mul,cover_cube]
    field_simp
  · have he : radius r = ‖f 0‖ := by
      rw [radius,← hf.cube,norm_pow,← Real.rpow_natCast_mul (norm_nonneg _)]
      norm_num
    rw [he]
    apply ht.norm.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn := cover_ne (show s ≠ 0 from hs)
    have he' : ‖s‖ ^ (2/3:ℝ) = ‖cover s‖^2 := by
      conv_lhs => rw [← cover_cube s,norm_pow,← Real.rpow_natCast_mul (norm_nonneg _)]
      norm_num
    change ‖f (cover s)‖ = ‖loc v 2 f (cover s) - v‖ / _
    rw [he',loc,add_sub_cancel_left,norm_mul,norm_pow,mul_div_cancel_left₀ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]

theorem cover_order {J : ℂ → ℂ} (hJ : Exact J 12) : Exact (fun s => J (cover s)) 4 := by
  obtain ⟨b,hb,ht⟩ := hJ
  refine ⟨b,hb,?_⟩
  apply (ht.comp cover_lim).congr'
  filter_upwards with s
  change J (cover s) / cover s ^ 12 = J (cover s) / s^4
  rw [show 12 = 3*4 by rfl,pow_mul,cover_cube]

theorem fourth_order (m : ℕ) (v r a : ℂ)
    (ht : (F m v r).rootMultiplicity a = 3) (ha : Alone (F m v r) a) :
    4 ≤ (outer m).rootMultiplicity r ∧
      ((outer m).rootMultiplicity r = 4 ↔ Alone (D m r) v) := by
  have hit := hit_iff.mpr ht
  obtain ⟨f,g,h,_,_,_,c⟩ := heat_cluster hit
  have hi := (inner_order hit).2.mpr ha
  have he := shifted (outer m) (outer_order m).1 r 3 (by decide)
  simp only [outer_eval] at he
  have fx : ∀ t, (heats m r t).natDegree = (heats m r 0).natDegree ∧
      (heats m r t).leadingCoeff = (heats m r 0).leadingCoeff := by
    intro t
    simp only [heats,(fixed_degree _ _).1,(fixed_degree _ _).2,and_self]
  have h' := c.account (vary_q m r) (fun _ => D_ne _ _) (by simpa [heats] using hi) fx he
  simp only [heats,zero_pow (by decide : 3 ≠ 0),add_zero] at h'
  rw [← h'.2]
  omega

#print axioms Track.limits
#check fourth_order
#print axioms fourth_order

end CubicAppell.Triple
