import Variation
import Three

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {b d : ℂ}

namespace Probe
variable (p q : Probe b d)

def sDot (B E : ℂ) := -(p.evenRow B E)/p.D
def zDot (A C : ℂ) := -p.x*(p.oddRow A C)/p.D

theorem zDot_c : p.zDot 0 1 ≠ 0 := by
  simp only [zDot,oddRow,mul_zero,zero_add,mul_one]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr p.nx) (by norm_num)) p.D_ne

theorem odd_det (h : p.t ≠ q.t) :
    p.zDot 1 0 * q.zDot 0 1 - p.zDot 0 1 * q.zDot 1 0 =
      p.x*q.x*(5760*(p.L-q.L))/(p.D*q.D) ∧
      p.x*q.x*(5760*(p.L-q.L))/(p.D*q.D) ≠ 0 := by
  constructor
  · unfold zDot oddRow
    rw [div_mul_div_comm,div_mul_div_comm,← sub_div]; ring
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero p.nx q.nx)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (p.odd_separate q h))))
      (mul_ne_zero p.D_ne q.D_ne)

theorem even_det (h : p.M ≠ q.M) :
    p.sDot 1 0 * q.sDot 0 1 - p.sDot 0 1 * q.sDot 1 0 =
      10800*(p.M-q.M)/(p.D*q.D) ∧ 10800*(p.M-q.M)/(p.D*q.D) ≠ 0 := by
  constructor
  · unfold sDot evenRow
    rw [div_mul_div_comm,div_mul_div_comm,← sub_div]; ring
  · exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))
      (mul_ne_zero p.D_ne q.D_ne)

theorem odd_inj (h : p.t ≠ q.t) {A C A' C' : ℂ}
    (hp : p.zDot A C = p.zDot A' C') (hq : q.zDot A C = q.zDot A' C') :
    A = A' ∧ C = C' := by
  have cancel (r : Probe b d) (g : r.zDot A C = r.zDot A' C') :
      40*r.L*A+144*C = 40*r.L*A'+144*C' := by
    unfold zDot at g
    exact mul_left_cancel₀ (neg_ne_zero.mpr r.nx) ((div_left_inj' r.D_ne).mp g)
  have e := cancel p hp
  have a : A = A' := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (p.odd_separate q h))
    linear_combination (e - cancel q hq)/40
  subst A'
  exact ⟨rfl,by linear_combination e/144⟩

theorem even_inj (h : p.M ≠ q.M) {B E B' E' : ℂ}
    (hp : p.sDot B E = p.sDot B' E') (hq : q.sDot B E = q.sDot B' E') :
    B = B' ∧ E = E' := by
  have cancel (r : Probe b d) (g : r.sDot B E = r.sDot B' E') :
      90*r.M*B+120*E = 90*r.M*B'+120*E' := by
    unfold sDot at g
    exact neg_inj.mp ((div_left_inj' r.D_ne).mp g)
  have e := cancel p hp
  have a : B = B' := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination (e - cancel q hq)/90
  subst B'
  exact ⟨rfl,by linear_combination e/120⟩

end Probe

namespace Frame

def rows (f : Frame b d) (k l i j : Fin 3) (x : ℂ × ℂ × ℂ × ℂ) :=
  ((f.point k).sDot x.2.1 x.2.2.2, (f.point l).sDot x.2.1 x.2.2.2,
   (f.point i).zDot x.1 x.2.2.1, (f.point j).zDot x.1 x.2.2.1)

theorem rows_injective (f : Frame b d) {k l i j : Fin 3}
    (ev : (f.point k).M ≠ (f.point l).M) (od : i ≠ j) :
    Function.Injective (f.rows k l i j) := by
  rintro ⟨a,b₁,c,d₁⟩ ⟨a',b₂,c',d₂⟩ h
  simp only [rows,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := (f.point k).even_inj _ ev h.1 h.2.1
  obtain ⟨rfl,rfl⟩ := (f.point i).odd_inj _ (f.inj.ne od) h.2.2.1 h.2.2.2
  rfl

end Frame
end Timing
