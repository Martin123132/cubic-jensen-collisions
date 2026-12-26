import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Plane := ℂ × ℂ

/-- Spatial monomials under heat, with generator one half the second derivative. -/
def J : ℕ → Plane → ℂ
  | 0, _ => 1
  | 1, u => u.2
  | i+2, u => u.2 * J (i+1) u + (i+1 : ℂ) * u.1 * J i u

def K : ℕ → Plane → ℂ
  | 0, _ => 0
  | i+1, u => (i+1 : ℂ) * J i u

theorem jet (i : ℕ) (t x : ℂ) :
    HasDerivAt (fun y => J i (t,y)) (K i (t,x)) x := by
  induction i using Nat.twoStepInduction with
  | zero => simpa [J,K] using hasDerivAt_const x (1:ℂ)
  | one => simpa [J,K] using hasDerivAt_id' x
  | more i a b =>
    simp only [J]
    convert! ((hasDerivAt_id' x).mul b).add (a.const_mul ((i+1:ℂ)*t)) using 1
    cases i with
    | zero => simp [J,K]; ring
    | succ i => simp only [K,J,Nat.cast_succ]; ring

theorem smoothJ (i : ℕ) : ContDiff ℂ 1 (J i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_snd
  | more i a b => exact (contDiff_snd.mul b).add ((contDiff_const.mul contDiff_fst).mul a)

theorem smoothK (i : ℕ) : ContDiff ℂ 1 (K i) := by
  cases i with
  | zero => exact contDiff_const
  | succ i => exact contDiff_const.mul (smoothJ i)

theorem initial (i : ℕ) (x : ℂ) : J i (0,x) = x^i := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [J]
  | more i a b => simp [J,b,pow_succ,mul_comm]

theorem lower (i : ℕ) {u : Plane} (ht : u.1 ≠ 0) (hj : J i u = 0) :
    J (i+1) u ≠ 0 := by
  induction i with
  | zero => simp [J] at hj
  | succ i ih =>
    intro h
    rw [J,hj,mul_zero,zero_add] at h
    have hn : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    exact ih ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hn ht)) hj

theorem isolated {i : ℕ} (hi : 2 ≤ i) {u : Plane} (a : J i u = 0)
    (b : K i u = 0) : u = 0 := by
  rcases u with ⟨t,x⟩
  by_cases ht : t = 0
  · subst t
    rw [initial] at a
    exact Prod.ext rfl (eq_zero_of_pow_eq_zero a)
  cases i with
  | zero => omega
  | succ i =>
    rw [K] at b
    have hn : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    exact (lower i ht ((mul_eq_zero.mp b).resolve_left hn) a).elim

def zoom (c : ℂ) (u : Plane) : Plane := (c^2*u.1,c*u.2)

theorem scaleJ (i : ℕ) (c : ℂ) (u : Plane) : J i (zoom c u) = c^i * J i u := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [J,zoom]
  | more i a b =>
    simp only [J,b,a]
    simp only [zoom]
    ring

theorem scaleK (i : ℕ) (c : ℂ) (u : Plane) : c * K i (zoom c u) = c^i * K i u := by
  cases i with
  | zero => simp [K]
  | succ i => rw [K,K,scaleJ]; ring

end Nearby
