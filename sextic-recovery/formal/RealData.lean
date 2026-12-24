import RealShift
import SwitchRows

noncomputable section
open Set
namespace Sextic
set_option maxHeartbeats 2000000

def J (y : ℝ) := 49*y^9+77904*y^6+25608960*y^3-1791590400
def den (y : ℝ) := 7*y^6+5904*y^3-414720
def num (y : ℝ) := 72*y*(y^3-480)
def zValue (b y : ℝ) := (3*b^3*y^2+96*b^2+40*b*y)/(8*y)

lemma choose_y : ∃ y ∈ Ioo (3:ℝ) 4, J y = 0 := by
  have hc : Continuous J := by unfold J; fun_prop
  have hl : J 3 < 0 := by norm_num [J]
  have hr : 0 < J 4 := by norm_num [J]
  exact intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 4) hc.continuousOn ⟨hl,hr⟩

lemma bounds_b {y : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) :
    den y < 0 ∧ 0 < num y / den y ∧ num y / den y < 16 := by
  obtain ⟨hl,hr⟩ := hy
  have h0 : 0 < y := by linarith
  have h3 : 27 < y^3 := by linarith only [pow_lt_pow_left₀ hl (by norm_num : (0:ℝ) ≤ 3) (by decide : (3:ℕ) ≠ 0)]
  have h4 : y^3 < 64 := by linarith only [pow_lt_pow_left₀ hr h0.le (by decide : (3:ℕ) ≠ 0)]
  have h6 : y^6 < 4096 := by linarith only [pow_lt_pow_left₀ hr h0.le (by decide : (6:ℕ) ≠ 0)]
  have hk : den y < -8192 := by unfold den; linarith
  have hkn : den y < 0 := by linarith
  have hn : num y < 0 := mul_neg_of_pos_of_neg (by positivity : 0 < 72*y) (by linarith)
  refine ⟨hkn,div_pos_of_neg_of_neg hn hkn,(div_lt_iff_of_neg hkn).mpr ?_⟩
  unfold num
  nlinarith [mul_pos h0 (sub_pos.mpr h3)]

lemma bounds_c {b y : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) (hb : 0 < b) (hb' : b < 16) :
    0 < zValue b y ∧ zValue b y < 100^2 := by
  obtain ⟨hl,hr⟩ := hy
  have h0 : 0 < y := by linarith
  unfold zValue
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hh : 3*b^3*y^2+96*b^2+40*b*y ≤ 3*(16:ℝ)^3*4^2+96*16^2+40*16*4 := by gcongr
  linarith

lemma bounds_mid {b c y : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) (hb : 0 < b) (hb' : b < 16)
    (hc : -100 < c) (hc' : c < 100) : -460 < midD b c (y/4) ∧ midD b c (y/4) < 460 := by
  obtain ⟨hl,hr⟩ := hy
  have h0 : 0 < y := by linarith
  have hh : b^2*y ≤ (16:ℝ)^2*4 := by gcongr
  unfold midD
  constructor <;> nlinarith [mul_pos (by linarith : 0 < c+100) h0,
    mul_pos (by linarith : 0 < 100-c) h0, show 0 ≤ b^2*y by positivity]

lemma real_equations {y b c : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) (hj : J y = 0)
    (hk : den y ≠ 0) (hb : b = num y / den y) (hc : c^2 = zValue b y) :
    M6 b y (c^2) = 0 ∧ M8 b y (c^2) = 0 ∧ M9 b y (c^2) = 0 := by
  have h0 : 0 < y := by linarith [hy.1]
  have he := (eq_div_iff hk).mp hb
  have h6 : M6 b y (c^2) = 0 := by
    apply (mul_eq_zero.mp (show den y ^ 2 * M6 b y (c^2) = 0 from ?_)).resolve_left (pow_ne_zero _ hk)
    unfold M6
    calc
      _ = (b*den y)^2*y^2 - 48*(b*den y)*den y + 4*y*den y^2 := by ring
      _ = 4*y^4*J y := by rw [he]; unfold J den num; ring
      _ = 0 := by rw [hj,mul_zero]
  have h8 : M8 b y (c^2) = 0 := by
    unfold zValue at hc
    unfold M8
    linear_combination (eq_div_iff (by positivity : 8*y ≠ 0)).mp hc
  refine ⟨h6,h8,?_⟩
  have hId : y^2 * (8*y*M9 b y (c^2) - (4*y^3-1152)*M8 b y (c^2)) =
      16*(b*den y-num y) + 12*M6 b y (c^2)*(2*b^2*y^4+b*y^5-48*b*y^2+144*y^3-11520) := by
    unfold M9 M8 M6 den num
    ring
  rw [h8,h6,he] at hId
  simp [h0.ne'] at hId
  exact hId

end Sextic
