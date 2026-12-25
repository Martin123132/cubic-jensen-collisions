import RealData
import Exceptional

noncomputable section
open Polynomial Set
namespace Sextic
set_option maxHeartbeats 2000000

def beta (y : ℝ) := num y / den y
def gamma (y : ℝ) := Real.sqrt (zValue (beta y) y)

def realInput (y c : ℝ) : ℝ[X] :=
  F (-100) 1 (beta y) c (midD (beta y) c (y/4))

theorem real_upper {p q : ℝ[X]} (hp : Sext p) (hq : Sext q) (h : Matches 10 p q) :
    Mirrors p q := by
  rcases classify real_cube hp hq h with hm | ⟨_,_,v,_,hv,_⟩
  · exact hm
  nlinarith [sq_nonneg v]

lemma match_real_nine {b y c : ℝ}
    (h : M6 b y (c^2) = 0 ∧ M8 b y (c^2) = 0 ∧ M9 b y (c^2) = 0) :
    Matches 9 (F (-100) 1 b c (midD b c (y/4))) (F (-100) 1 b (-c) (midD b (-c) (y/4))) := by
  obtain ⟨h6,h8,h9⟩ := h
  have hw : 4*(y/4) = y := by ring
  apply through_nine
  · rfl
  · rfl
  · rw [r5,r5,neg_sq]
  · apply sub_eq_zero.mp
    rw [middle6,hw,h6,mul_zero]
  · exact middle7 ..
  · apply sub_eq_zero.mp
    rw [middle8,hw,h8,mul_zero]
  · apply sub_eq_zero.mp
    rw [middle9,hw,h9,mul_zero]

lemma no_mirror {b c d D : ℝ} (hc : 0 < c) :
    ¬ Mirrors (F (-100) 1 b c d) (F (-100) 1 b (-c) D) := by
  rintro (h|h)
  · linarith [(unique_F h).2.2.2.1]
  rw [flip] at h
  linarith [(unique_F h).2.1]

theorem real_witness (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) (hj : J y = 0) :
    let p := realInput y (gamma y)
    let q := realInput y (-gamma y)
    Sext p ∧ Sext q ∧ SixReal p ∧ SixReal q ∧ Matches 9 p q ∧ ¬ Matches 10 p q ∧ ¬ Mirrors p q := by
  obtain ⟨hk,hb,hb'⟩ := bounds_b hy
  obtain ⟨hz,hz'⟩ := bounds_c hy hb hb'
  have hc : 0 < gamma y := Real.sqrt_pos.2 hz
  have hs : (gamma y)^2 = zValue (beta y) y := Real.sq_sqrt hz.le
  have hc' : gamma y < 100 := by
    change zValue (beta y) y < 100^2 at hz'
    nlinarith
  have hreal (c : ℝ) (h1 : -100 < c) (h2 : c < 100) : SixReal (realInput y c) := by
    obtain ⟨hd,hd'⟩ := bounds_mid hy hb hb' h1 h2
    exact explicit_shift hb hb' h1 h2 hd hd'
  have hn : ¬ Mirrors (realInput y (gamma y)) (realInput y (-gamma y)) := no_mirror hc
  exact ⟨sext_F ..,sext_F ..,hreal _ (by linarith) hc',hreal _ (by linarith) (by linarith),
    match_real_nine (real_equations hy hj hk.ne rfl hs),
    fun h => hn (real_upper (sext_F ..) (sext_F ..) h),hn⟩

end Sextic
