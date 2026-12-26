import EveryDegree
import Family
import RealSix
import SixTimes

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 230000
set_option maxRecDepth 7000


def Centred (n : ℕ) (P : ℂ[X]) : Prop := P.coeff (n-1) = 0

def Restricted (P : ℂ[X]) : Prop :=
  Centred 6 P ∧ P.coeff 4 = -15 ∧
  (∃ p : ℝ[X], p.map (algebraMap ℝ ℂ) = P ∧ Sextic.SixReal p) ∧
  (times P).card = 15 ∧ (times P).Nodup

theorem centred {n : ℕ} (hn : 2 ≤ n) (c : ℂ) (h : ℝ) : Centred n (input n 0 c h) := by
  have e : (origin n).coeff (n-1) = 0 := by
    simp only [origin,heat,series,finsetSum_coeff,coeff_C_mul,coeff_iterate_derivative,
      coeff_X_pow,nsmul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    split
    · omega
    · simp
  simp only [Centred,input,perturb,coord,mul_zero,map_zero,zero_mul,zero_add,coeff_add,e,coeff_C]
  split
  · omega
  · rfl

theorem class_six (c h : ℝ) (g : Sextic.SixReal (realSix c h))
    (t : (times (input 6 1 (c:ℂ) h)).Nodup) : Restricted (input 6 1 (c:ℂ) h) := by
  obtain ⟨a,b⟩ := fix_coeffs c h
  have s : (input 6 1 (c:ℂ) h).Monic ∧ (input 6 1 (c:ℂ) h).natDegree = 6 :=
    pert_shape (by decide) _
  exact ⟨a,b,⟨_,real_id c h,g⟩,time_card (n := 6) (by decide) s.1 s.2,t⟩

theorem every_degree (n : ℕ) (hn : 2 ≤ n) : Witness n 0 (Centred n) :=
  witness hn (all_apart hn) (Eventually.of_forall fun h => ⟨centred hn _ h,centred hn _ h⟩)

theorem restricted_six : Witness 6 1 Restricted := by
  apply witness (by decide) six_apart
  filter_upwards [self_mem_nhdsWithin,real_roots 0,real_roots 1] with h hh s t
  obtain ⟨nd,ne⟩ := six_simple (h := h) hh
  constructor
  · simpa only [Complex.ofReal_zero] using class_six 0 h s (by rw [Complex.ofReal_zero]; exact nd)
  · simpa only [Complex.ofReal_one] using class_six 1 h t (by rw [Complex.ofReal_one]; exact ne)

end Sharp
