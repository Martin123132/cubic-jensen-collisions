import RealShift
import FifthRecord
import FullTiming

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Sharp
open Global Sextic
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- T1, section 7. Real-rootedness throughout a closed interval, not
just openness at one input. The last step uses paper ten's IVT helpers. -/
theorem alternating {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 32) :
    SixReal (F (-100) 0 0 c 0) := by
  let p := F (-100) 0 0 c 0
  have h0 : 0 < p.eval (-40) := by
    norm_num [p,F]
    linarith
  have h1 : p.eval (-20) < 0 := by
    norm_num [p,F]
    linarith
  have h2 : 0 < p.eval (-10) := by
    norm_num [p,F]
    linarith
  have h3 : p.eval (0) < 0 := by
    norm_num [p,F]
  have h4 : 0 < p.eval (10) := by
    norm_num [p,F]
    linarith
  have h5 : p.eval (20) < 0 := by
    norm_num [p,F]
    linarith
  have h6 : 0 < p.eval (40) := by
    norm_num [p,F]
    linarith
  obtain ⟨x0,hx0,hr0⟩ := falling p (by norm_num) h0 h1
  obtain ⟨x1,hx1,hr1⟩ := rising p (by norm_num) h1 h2
  obtain ⟨x2,hx2,hr2⟩ := falling p (by norm_num) h2 h3
  obtain ⟨x3,hx3,hr3⟩ := rising p (by norm_num) h3 h4
  obtain ⟨x4,hx4,hr4⟩ := falling p (by norm_num) h4 h5
  obtain ⟨x5,hx5,hr5⟩ := rising p (by norm_num) h5 h6
  exact ⟨x0,x1,x2,x3,x4,x5,hx0.2.trans hx1.1,hx1.2.trans hx2.1,
    hx2.2.trans hx3.1,hx3.2.trans hx4.1,hx4.2.trans hx5.1,hr0,hr1,hr2,hr3,hr4,hr5⟩

def path (c : ℝ) : ℂ[X] := F (-100) 0 0 (c:ℂ) 0

/-- All restrictions are imposed simultaneously on each actual polynomial. -/
def Regular (P : ℂ[X]) : Prop :=
  Sext P ∧ ‖raw P‖ ≤ 15000000 ∧ P.coeff 4 = -1500 ∧
  (∃ p : ℝ[X], Sext p ∧ SixReal p ∧ p.map Complex.ofRealHom = P) ∧
  (record P).roots.card = 15 ∧ (record P).roots.Nodup ∧ Squarefree (record P)

theorem path_real (c : ℝ) :
    (F (-100) 0 0 c 0).map Complex.ofRealHom = path c := by
  simp [F,path]

theorem coefficients (c : ℝ) :
    raw (path c) = (-1500,0,450000,144*(c:ℂ),-15000000) := by
  change raw (polynomial (-100,0,0,(c:ℂ),0)) = _
  rw [raw_forward]
  norm_num [forward]

theorem path_size {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 32) :
    ‖raw (path c)‖ ≤ 15000000 := by
  rw [coefficients]
  simp only [Prod.norm_def,max_le_iff,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (show 0 < c by linarith)]
  norm_num
  linarith

theorem regular_path {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 32) : Regular (path c) := by
  have h : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have c4 := congrArg Prod.fst (coefficients c)
  exact ⟨sext_F ..,path_size hc hc',c4,
    ⟨F (-100) 0 0 c 0,sext_F ..,alternating hc hc',path_real c⟩,fifteen (-100) c h⟩

theorem path_flip (c : ℝ) : (path c).comp (-X) = path (-c) := by
  rw [path,path,Sextic.flip,neg_zero,Complex.ofReal_neg]

theorem raw_distance (c d : ℝ) :
    dist (raw (path c)) (raw (path d)) = 144 * |c-d| := by
  have h : dist (144*(c:ℂ)) (144*(d:ℂ)) = 144 * |c-d| := by
    rw [dist_eq_norm,← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  rw [coefficients,coefficients]
  simp only [Prod.dist_eq,dist_self,h]
  have hn : 0 ≤ 144 * |c-d| := by positivity
  rw [max_eq_left hn,max_eq_right hn,max_eq_right hn,max_eq_right hn]

theorem path_distance {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    sourceDist (path c) (path d) = 144 * |c-d| := by
  rw [sourceDist,path_flip,raw_distance,raw_distance]
  apply min_eq_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [abs_of_nonneg (show 0 ≤ c - -d by linarith)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Sharp
end Timing
