import Core
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Martin Ollett | A4 | private formalization by OpenAI Codex. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Polynomial

def S (a u v : ℂ) : ℝ := a.im * (u.re*v.im - u.im*v.re)

theorem size_pos {u : ℂ} (hu : u ≠ 0) : 0 < u.re^2 + u.im^2 := by
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h => hu (Complex.ext hr h)
    positivity
  · positivity

theorem scaled (a c u v : ℂ) (h : S a u v ≤ 0) : S a (c*u) (c*v) ≤ 0 := by
  have he : S a (c*u) (c*v) = (c.re^2 + c.im^2)*S a u v := by
    simp [S]; ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

def Safe (p : ℂ[X]) : Prop := ∀ a : ℂ, a.im ≠ 0 → p.eval a = 0 → p = 0

theorem Safe.sign (p : ℂ[X]) (hp : Safe p) (a : ℂ) (ha : a.im ≠ 0) :
    S a (p.eval a) (p.derivative.eval a) ≤ 0 ∧
    (S a (p.eval a) (p.derivative.eval a) = 0 → p.natDegree = 0) := by
  by_cases hd : p.natDegree = 0
  · refine ⟨?_, fun _ => hd⟩
    rw [eq_C_of_natDegree_eq_zero hd]
    simp [S]
  have hn : p ≠ 0 := fun h => hd (by simp [h])
  obtain ⟨r,hr⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have hir : r.im = 0 := by
    by_contra h
    exact hn (hp r h hr)
  obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr hr
  have bn : b ≠ 0 := fun h => hn (by rw [hb,h,mul_zero])
  have bs : Safe b := by
    intro z hz he
    exact (hn (hp z hz (by rw [hb,eval_mul,he,mul_zero]))).elim
  have lt : b.natDegree < p.natDegree := by
    rw [hb, natDegree_mul (X_sub_C_ne_zero _) bn, natDegree_X_sub_C]
    omega
  have ih := (Safe.sign b bs a ha).1
  have hpos := size_pos (u := b.eval a) (fun h => bn (bs a ha h))
  have eq : S a (p.eval a) (p.derivative.eval a) =
      -(a.im^2 * ((b.eval a).re^2 + (b.eval a).im^2)) +
      ((a.re-r.re)^2 + a.im^2)*S a (b.eval a) (b.derivative.eval a) := by
    rw [hb]
    simp [S,derivative_mul,hir]
    ring
  have neg : S a (p.eval a) (p.derivative.eval a) < 0 := by
    rw [eq]
    exact add_neg_of_neg_of_nonpos (neg_neg_of_pos (by positivity))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ih)
  exact ⟨neg.le,fun h => (neg.ne h).elim⟩
termination_by p.natDegree

def step (t : ℝ) (p : ℂ[X]) : ℂ[X] := p.derivative + C (t : ℂ)*p

theorem step_sign (t : ℝ) (p : ℂ[X]) (a : ℂ) :
    S a (p.eval a) ((step t p).eval a) = S a (p.eval a) (p.derivative.eval a) := by
  unfold S
  apply congrArg (a.im * ·)
  simp [step]
  ring

theorem step_safe (t : ℝ) {p : ℂ[X]} (hp : Safe p) : Safe (step t p) := by
  intro a ha he
  have hd := (hp.sign _ a ha).2 (by rw [← step_sign t,he]; simp [S])
  rw [eq_C_of_natDegree_eq_zero hd] at he ⊢
  simp [step] at he
  simp [step, he]

def row (t : ℝ) (p : ℂ[X]) : ℕ → ℂ[X]
  | 0 => p
  | j+1 => step t (row t p j)

theorem row_safe (t : ℝ) {p : ℂ[X]} (hp : Safe p) (j : ℕ) : Safe (row t p j) := by
  induction j with
  | zero => exact hp
  | succ j ih => exact step_safe t ih

def Signs (a : ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ j, S a (z j) (z (j+1)) ≤ 0 ∧
    ∀ b : ℝ, S a (z (j+1) - b*z j) (z (j+2) - b*z (j+1)) ≤ 0

theorem row_signs (t : ℝ) {p : ℂ[X]} (hp : Safe p) {a : ℂ} (ha : a.im ≠ 0) :
    Signs a (fun j => (row t p j).eval a) := by
  intro j
  have hs := row_safe t hp j
  change S a ((row t p j).eval a) ((step t (row t p j)).eval a) ≤ 0 ∧ _
  refine ⟨by rw [step_sign]; exact (hs.sign _ a ha).1,?_⟩
  intro b
  have sub : row t p (j+1) - C (b:ℂ)*row t p j = step (t-b) (row t p j) := by
    rw [row]
    simp only [step,Complex.ofReal_sub,map_sub]
    ring
  have sub' : row t p (j+2) - C (b:ℂ)*row t p (j+1) =
      step t (row t p (j+1) - C (b:ℂ)*row t p j) := by
    change step t (row t p (j+1)) - C (b:ℂ)*step t (row t p j) = _
    simp only [step,map_sub,derivative_mul,derivative_C]; ring
  have v (f : ℂ[X]) : (b:ℂ)*f.eval a = (C (b:ℂ)*f).eval a := by simp
  rw [v,v,← eval_sub,← eval_sub,sub',sub,step_sign]
  exact ((step_safe (t-b) hs).sign _ a ha).1

#print axioms row_signs
end CubicAppell.Edge
