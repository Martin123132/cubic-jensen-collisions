import RealArc
import RadialTiming

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Sharp
open Global Sextic
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

def seed : Source := (0,0,1,0)
def price : ℝ := timing seed 0

theorem price_pos : 0 < price := by
  apply lt_of_le_of_ne (optimal_time ..).1
  intro e
  obtain ⟨s,hs⟩ := (timing_zero_iff ..).mp e.symm
  cases s <;> simp [seed,act,mirror] at hs

theorem path_scale (r : ℝ) :
    polynomial (-100,dilate r seed) = path (r^5) := by
  simp [polynomial,path,dilate,seed]

theorem path_times {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    timeDist (path (r^5)) (path (s^5)) = |r^2-s^2| * price := by
  rw [← path_scale,← path_scale]
  exact radial_timing seed (-100) hr hs

theorem path_pair {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) :
    Regular (path (r^5)) ∧
    timeDist (path (r^5)) (path 1) = (r^2-1) * price ∧
    sourceDist (path (r^5)) (path 1) = 144 * (r^5-1) := by
  have h0 : 0 ≤ r := zero_le_one.trans hr
  have h5 := one_le_pow₀ hr (n := 5)
  have hb : r^5 ≤ 32 := (pow_le_pow_left₀ h0 hr' 5).trans_eq (by norm_num)
  have e := path_times h0 (s := 1) zero_le_one
  rw [one_pow,one_pow,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hr))] at e
  refine ⟨regular_path h5 hb,e,?_⟩
  rw [path_distance (pow_nonneg h0 _) zero_le_one,abs_of_nonneg (sub_nonneg.mpr h5)]

/-- Two elementary factorizations keep the comparison quantitative. -/
theorem arc_comparison {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) :
    360 * (r^2-1) ≤ 144 * (r^5-1) ∧ 144 * (r^5-1) ≤ 1488 * (r^2-1) := by
  have h0 : 0 ≤ r := zero_le_one.trans hr
  have ha : 0 ≤ (r-1)^2 * (2*r^3 + 4*r^2 + 6*r + 3) := by positivity
  have hb : 0 ≤ (r-1)*(2-r) * (3*r^3 + 9*r^2 + 21*r + 14) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')) (by positivity)
  constructor
  · linear_combination 72 * ha
  · linear_combination 48 * hb

/-- For *every* prescribed small price, not just along a sequence. One
reference polynomial is fixed throughout. -/
theorem prescribed {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3*price) :
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ 32 ∧ Regular (path c) ∧ timeDist (path c) (path 1) = t ∧
      360*t ≤ sourceDist (path c) (path 1)*price ∧
      sourceDist (path c) (path 1)*price ≤ 1488*t := by
  let r := Real.sqrt (1 + t / price)
  have h := price_pos
  have hd := div_nonneg ht h.le
  have hu := (div_le_iff₀ h).mpr ht'
  have he : r^2 = 1 + t / price := Real.sq_sqrt (by linarith)
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 1 ≤ r := by nlinarith
  have hr' : r ≤ 2 := by nlinarith
  have et : (r^2-1)*price = t := by rw [he,add_sub_cancel_left,div_mul_cancel₀ _ h.ne']
  obtain ⟨hgood,hT,hD⟩ := path_pair hr hr'
  obtain ⟨lo,hi⟩ := arc_comparison hr hr'
  refine ⟨r^5,one_le_pow₀ hr,(pow_le_pow_left₀ hn hr' 5).trans_eq (by norm_num),
    hgood,hT.trans et,?_⟩
  rw [hD,← et,← mul_assoc,← mul_assoc (1488:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right lo h.le,mul_le_mul_of_nonneg_right hi h.le⟩

end Sharp
end Timing
