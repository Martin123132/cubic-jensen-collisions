import Uniform
import Translate

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The returned time is a zero of Mathlib's actual discriminant, and
the spatial location witnessing that collision is retained. -/
def Collision (P : ℂ[X]) (t : ℂ) : Prop :=
  (heat t P).discr = 0 ∧
  ∃ z : ℂ, (heat t P).eval z = 0 ∧ (heat t P).derivative.eval z = 0

theorem witness {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]} (hp : P.natDegree = n)
    {a : ℂ} {B : ℝ} (h : Hits (shifted n a P) B) :
    ∃ t : ℂ, Collision P t ∧ ‖t‖ ≤ B := by
  obtain ⟨u,hu,hj,hk⟩ := h
  rw [← translated hp] at hj
  rw [← translated_deriv hp] at hk
  have dp : 0 < (heat u.1 P).natDegree := by rw [degree_heat _ (by omega)]; omega
  exact ⟨u.1,⟨discriminant_zero dp hj hk,u.2+a,hj,hk⟩,hu⟩

theorem radius_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℂ[X]) (a : ℂ) (r : ℝ), P.Monic → P.natDegree = n →
      0 ≤ r → ‖P.eval a‖ ≤ r^n → ‖P.derivative.eval a‖ ≤ r^(n-1) →
      ∃ t : ℂ, Collision P t ∧ ‖t‖ ≤ C*r^2 := by
  obtain ⟨B,b,un⟩ := uniform n
  refine ⟨B,b,?_⟩
  intro P a r mon hp hr hj hk
  rcases hr.eq_or_lt with e|pos
  · subst r
    rw [zero_pow (by omega : n ≠ 0)] at hj
    rw [zero_pow (by omega : n-1 ≠ 0)] at hk
    have j : P.eval a = 0 := norm_le_zero_iff.mp hj
    have k : P.derivative.eval a = 0 := norm_le_zero_iff.mp hk
    have ep : heat 0 P = P := by
      unfold heat series
      rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [multiplier]
      intro i _ ne
      simp [multiplier,zero_pow ne]
    refine ⟨0,?_,by simp⟩
    unfold Collision
    rw [ep]
    exact ⟨discriminant_zero (by omega) j k,a,j,k⟩
  have top : shifted n a P (Fin.last n) = 1 := by
    change (taylor a P).coeff n = 1
    rw [← hp,coeff_taylor_natDegree,mon.leadingCoeff]
  have low : small (shifted n a P) r := by
    intro i hi
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e|e
    · simpa [shifted,e] using hj
    · simp only [shifted,e,taylor_coeff_one,pow_one]
      exact (mul_le_mul_of_nonneg_right hk hr).trans_eq (by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)])
  obtain ⟨d,nd,fam⟩ := normalise hn top pos low
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have h := unscale nd nr (un _ fam)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,mul_comm] at h
  exact witness hn hp h

theorem root_power {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    (x^((1:ℝ)/k))^k = x ∧ (x^((1:ℝ)/k))^2 = x^((2:ℝ)/k) := by
  have ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Real.rpow_mul_natCast hx,div_mul_cancel₀ _ ne,Real.rpow_one,
      ← Real.rpow_mul_natCast hx,Nat.cast_ofNat,div_mul_eq_mul_div,one_mul]
  exact ⟨rfl,rfl⟩

/-- R1, equation (3), with no size, centring or rank condition. -/
theorem approximate_double_root (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℂ[X]) (a : ℂ), P.Monic → P.natDegree = n →
      ∃ t : ℂ, Collision P t ∧
        ‖t‖ ≤ C * max (‖P.eval a‖ ^ ((2:ℝ)/n))
          (‖P.derivative.eval a‖ ^ ((2:ℝ)/(n-1:ℕ))) := by
  obtain ⟨C,hc,go⟩ := radius_bound n hn
  refine ⟨C,hc,?_⟩
  intro P a mon hp
  let x := ‖P.eval a‖ ^ ((1:ℝ)/n)
  let y := ‖P.derivative.eval a‖ ^ ((1:ℝ)/(n-1:ℕ))
  have nx : 0 ≤ x := Real.rpow_nonneg (norm_nonneg _) _
  have ny : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨hx,ex⟩ := root_power (norm_nonneg (P.eval a)) (by omega : 0 < n)
  obtain ⟨hy,ey⟩ := root_power (norm_nonneg (P.derivative.eval a)) (by omega : 0 < n-1)
  have j : ‖P.eval a‖ ≤ (max x y)^n :=
    hx.symm.trans_le (pow_le_pow_left₀ nx (le_max_left _ _) n)
  have k : ‖P.derivative.eval a‖ ≤ (max x y)^(n-1) :=
    hy.symm.trans_le (pow_le_pow_left₀ ny (le_max_right _ _) _)
  obtain ⟨t,ht,lt⟩ := go P a (max x y) mon hp (nx.trans (le_max_left _ _)) j k
  refine ⟨t,ht,lt.trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  rw [← ex,← ey]
  rcases max_choice x y with h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end Nearby
