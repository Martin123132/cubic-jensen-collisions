import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Polynomial.FieldDivision
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def U (b t : ℂ) := t^2 - 3*b
def V (b d t : ℂ) := t^3 - 9*b*t + 3*d
def origin (b d t : ℂ) := t^3 + 6*b*t + 8*d
def block (b d t : ℂ) := 5*U b t ^ 3 - 2*V b d t ^ 2
def speed (b d t : ℂ) := 6*U b t * (5*t*U b t - 2*V b d t)

def Usable (b d t : ℂ) : Prop :=
  block b d t = 0 ∧ origin b d t ≠ 0 ∧ speed b d t ≠ 0

/-- The three discarded configurations, before dividing by the heat. -/
def Lost (b d t : ℂ) : Prop :=
  (b = t^2/3 ∧ d = 2*t^3/3) ∨
  (b = -t^2/2 ∧ d = t^3/4) ∨
  (b = t^2/8 ∧ d = -7*t^3/32)

variable {b d t s : ℂ}

theorem lost_of_not_usable (hb : block b d t = 0) (hn : ¬ Usable b d t) :
    Lost b d t := by
  by_cases h : origin b d t = 0
  · have hd : d = -(t^3 + 6*b*t)/8 := by unfold origin at h; linear_combination h/8
    subst d
    have hf : (t^2 + 2*b)^2 * (t^2 - 8*b) = 0 := by
      unfold block U V at hb
      linear_combination 32*hb/135
    rcases mul_eq_zero.mp hf with h1 | h2
    · have he : b = -t^2/2 := by linear_combination (eq_zero_of_pow_eq_zero h1)/2
      exact .inr (.inl ⟨he, by rw [he]; ring⟩)
    · have he : b = t^2/8 := by linear_combination -h2/8
      exact .inr (.inr ⟨he, by rw [he]; ring⟩)
  have hs : speed b d t = 0 := by
    by_contra hs
    exact hn ⟨hb,h,hs⟩
  unfold speed at hs
  unfold block at hb
  by_cases hu : U b t = 0
  · rw [hu] at hb
    have h2 : V b d t ^ 2 = 0 := by linear_combination -hb/2
    have hv : V b d t = 0 := eq_zero_of_pow_eq_zero h2
    unfold U at hu
    unfold V at hv
    have he : b = t^2/3 := by linear_combination -hu/3
    rw [he] at hv
    exact .inl ⟨he, by linear_combination hv/3⟩
  have hw := (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hu)
  have hz : U b t ^ 2 * (t^2 + 2*b) = 0 := by
    have e : U b t = t^2 - 3*b := rfl
    linear_combination -2*hb/15 + (5*t*U b t + 2*V b d t)*hw/15 + 2*(U b t)^2*e/3
  have ht := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hu)
  have he : b = -t^2/2 := by linear_combination ht/2
  unfold U V at hw
  rw [he] at hw
  exact .inr (.inl ⟨he, by linear_combination -hw/6⟩)

theorem Lost.unique (h : Lost b d t) (g : Lost b d s) : t = s := by
  by_cases hb : b = 0
  · have triv : ∀ u, Lost b d u → u = 0 := by
      intro u hu
      apply eq_zero_of_pow_eq_zero (n := 2)
      subst b
      rcases hu with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
      · linear_combination -3*e
      · linear_combination 2*e
      · linear_combination -8*e
    exact (triv t h).trans (triv s g).symm
  have types : ∀ u, Lost b d u →
      (2*b*u = d ∧ d^2 = 12*b^3) ∨
      (b*u = -2*d ∧ 2*d^2 = -b^3) ∨
      (7*b*u = -4*d ∧ 2*d^2 = 49*b^3) := by
    intro u hu
    rcases hu with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · left; rw [h₁,h₂]; constructor <;> ring
    · right; left; rw [h₁,h₂]; constructor <;> ring
    · right; right; rw [h₁,h₂]; constructor <;> ring
  have hn := pow_ne_zero 3 hb
  rcases types t h with ⟨e,r⟩ | ⟨e,r⟩ | ⟨e,r⟩ <;>
    rcases types s g with ⟨f,k⟩ | ⟨f,k⟩ | ⟨f,k⟩
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hb) (e.trans f.symm)
  · exfalso; apply hn; linear_combination (k-2*r)/25
  · exfalso; apply hn; linear_combination (2*r-k)/25
  · exfalso; apply hn; linear_combination (r-2*k)/25
  · exact mul_left_cancel₀ hb (e.trans f.symm)
  · exfalso; apply hn; linear_combination (r-k)/50
  · exfalso; apply hn; linear_combination (2*k-r)/25
  · exfalso; apply hn; linear_combination (k-r)/50
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hb) (e.trans f.symm)

end Timing
