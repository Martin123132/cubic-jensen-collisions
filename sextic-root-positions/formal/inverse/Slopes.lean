import Loss
import Sextic

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- Either choice of a spatial square root is allowed. -/
structure Probe (b d : ℂ) where
  t : ℂ
  x : ℂ
  good : Usable b d t
  nx : x ≠ 0
  sq : (x^2+5*t)^2 = 10 * U b t
  rel : (x^2+5*t)*U b t = 2*V b d t

variable {b d t : ℂ}

theorem probe_at (h : Usable b d t) : ∃ p : Probe b d, p.t = t := by
  obtain ⟨hb,ha,hs⟩ := h
  have hu : U b t ≠ 0 := by intro he; simp [speed,he] at hs
  let w := 2*V b d t / U b t
  have he : w * U b t = 2*V b d t := div_mul_cancel₀ _ hu
  have hw : w^2 = 10*U b t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    rw [← mul_pow,he]
    unfold block at hb
    linear_combination -2*hb
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (w-5*t) (show 0 < 2 by decide)
  have hx' : x^2 + 5*t = w := by linear_combination hx
  have hn : x ≠ 0 := by
    intro hz
    apply hs
    rw [speed,← he,← hx',hz]
    ring
  exact ⟨⟨t,x,⟨hb,ha,hs⟩,hn,by rw [hx',hw], by rw [hx',he]⟩, rfl⟩

namespace Probe

def L (p : Probe b d) := p.x^2 + 3*p.t
def M (p : Probe b d) := p.x^2 + p.t

def flip (p : Probe b d) : Probe b d :=
  ⟨p.t,-p.x,p.good,neg_ne_zero.mpr p.nx, by rw [neg_sq]; exact p.sq,
    by rw [neg_sq]; exact p.rel⟩

theorem w_ne (p : Probe b d) : p.x^2+5*p.t ≠ 0 := by
  intro h
  have e := p.sq
  rw [h] at e
  have hu : U b p.t = 0 := by linear_combination -e/10
  exact p.good.2.2 (by simp [speed,hu])

theorem quad (p : Probe b d) :
    6*p.t^2 - 4*p.L*p.t - p.L^2 - 30*b = 0 := by
  have e := p.sq
  unfold U at e
  unfold L
  linear_combination -e

theorem line (p : Probe b d) :
    4*(p.L^2+18*b)*p.t + p.L^3 + 12*b*p.L - 36*d = 0 := by
  have he : p.L*(p.t^2-3*b)+12*b*p.t-6*d = 0 := by
    have e := p.rel
    unfold U V at e
    unfold L
    linear_combination e
  linear_combination 6*he - p.L*p.quad

theorem odd_separate (p q : Probe b d) (ne : p.t ≠ q.t) : p.L ≠ q.L := by
  intro eq
  have f := q.line
  rw [← eq] at f
  have z : 4*(p.L^2+18*b)*(p.t-q.t) = 0 := by linear_combination p.line - f
  have h := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
  have pivot := (mul_eq_zero.mp h).resolve_left (by norm_num : (4:ℂ) ≠ 0)
  have repeated : ∀ r : Probe b d, r.L = p.L → 3*r.t = p.L := by
    intro r hr
    have k := r.quad
    rw [hr] at k
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination 3*k/2 + 5*pivot/2
  apply ne
  exact mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0)
    ((repeated p rfl).trans (repeated q eq.symm).symm)

theorem even_quad (p : Probe b d) :
    6*p.t^2 + 8*p.M*p.t + p.M^2 + 30*b = 0 := by
  have h := p.sq
  unfold U at h
  unfold M
  linear_combination h

theorem even_pair (p q : Probe b d) (ne : p.t ≠ q.t) (h : p.M = q.M) :
    6*(p.t+q.t)+8*p.M = 0 := by
  have g := q.even_quad
  rw [← h] at g
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_zero]
  linear_combination p.even_quad - g

theorem even_separate (p q r : Probe b d) (pq : p.t ≠ q.t) (pr : p.t ≠ r.t)
    (qr : q.t ≠ r.t) : p.M ≠ q.M ∨ p.M ≠ r.M := by
  by_cases h : p.M = q.M
  · right
    intro e
    apply qr
    linear_combination (even_pair p q pq h - even_pair p r pr e)/6
  exact Or.inl h

/-- Exact two spatial contacts, including the nonzero Jacobian pivot at either one. -/
theorem spatial (p : Probe b d) :
    (Sextic.F p.t 0 b 0 d).eval p.x = 0 ∧
    (derivative (Sextic.F p.t 0 b 0 d)).eval p.x = 0 ∧
    (derivative (derivative (Sextic.F p.t 0 b 0 d))).eval p.x =
      24*p.x^2*(p.x^2+5*p.t) ∧ 24*p.x^2*(p.x^2+5*p.t) ≠ 0 := by
  have e := p.sq
  have f := p.rel
  unfold U at e
  unfold U V at f
  refine ⟨?_,?_,?_,mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ p.nx)) p.w_ne⟩
  · simp [Sextic.F]
    linear_combination (p.x^2+5*p.t)*e - 20*f
  · simp [Sextic.F,derivative_mul,derivative_pow]
    linear_combination 6*p.x*e
  · simp [Sextic.F,derivative_mul,derivative_pow]
    linear_combination 6*e

end Probe
end Timing
