import SharpModel
import SexticHeat

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


theorem element (j : ℕ) :
    (X*C (2:ℂ)⁻¹ : ℂ[X])^j * C (j.factorial : ℂ)⁻¹ =
    C (multiplier 1 j) * X^j := by
  rw [mul_pow,mul_assoc,← map_pow,← map_mul,mul_comm]
  simp [multiplier,div_eq_mul_inv]

theorem four_terms {P : ℂ[X]} (hp : P.natDegree = 6) : symbolic P = Sextic.heat P := by
  have z (j : ℕ) (hj : 6 < j) : derivative^[j] P = 0 := iterate_derivative_eq_zero (by omega)
  rw [symbolic,hp,Sextic.heat]
  simp only [Finset.sum_range_succ,element]
  norm_num [z 8 (by decide),z 10 (by decide),z 12 (by decide),multiplier,Nat.factorial]

theorem seed_six (c : ℂ) :
    seed 6 1 c = Sextic.F 0 0 0 (1/144) (c/120) := by
  unfold seed Sextic.F
  norm_num
  rw [← map_mul,mul_div_cancel₀ _ (by norm_num),add_assoc]

theorem exact_six (c : ℂ) :
    (symbolic (seed 6 1 c)).discr =
      C (-4031078400000:ℂ) * Sextic.rho 0 0 (1/144) (c/120) := by
  have e := Sextic.record_F (0:ℂ) 0 0 (1/144) (c/120)
  rw [Sextic.record,map_zero,add_zero,comp_X] at e
  rw [four_terms (seed_shape (by decide : 2 ≤ 6) 1 c).2,seed_six,← e,← mul_assoc,
    ← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]

end Sharp
