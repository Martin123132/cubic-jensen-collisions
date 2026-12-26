import Points
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Sextic
variable {K : Type} [Field K] [CharZero K]

def shift (h : K) : K := -h^2/3 - 1/36
def a3 (h : K) : K := h^2/24 - 1/216
def b4 (h : K) : K := -h^4/90 + h^2/108 - 1/1296
def c5 (h : K) : K := h^5/144 - h^4/144 + 5*h^2/2592 - 1/7776
def d6 (h : K) : K := h^6/540 - h^5/144 - 17*h^4/8640 + h^2/2592 - 1/46656

/-- The two centred sources are Q h and Q (-h). -/
def Q (h : K) : K[X] := F (shift h) (a3 h) (b4 h) (c5 h) (d6 h)

omit [CharZero K] in
theorem centred (h : K) : Sext (Q h) := sext_F ..

theorem common (h : K) : (Q h).coeff 4 = -5/12-5*h^2 := by
  simp only [Q,F,coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num [shift]
  ring

def cluster (z : K) := z^5 - 5*z^3 + 4*z + 1

theorem construction (h x : K) :
    (Q h).eval x = (x + 1/6 - 1) * ((x+1/6)^5 - 5*h^2*(x+1/6)^3 + 4*h^4*(x+1/6) + h^5) := by
  simp [Q,F,shift,a3,b4,c5,d6]
  ring

theorem fixed (h : K) : (Q h).eval (5/6) = 0 := by
  rw [construction]; ring

theorem at_cluster (h z : K) :
    (Q h).eval (-1/6+h*z) = (h*z-1)*h^5 * cluster z := by
  rw [construction]; unfold cluster; ring

theorem inequivalent {h : K} (hh : h ≠ 0) (hs : 9*h^2 ≠ 1) :
    ¬ Mirrors (Q h) (Q (-h)) := by
  have c (s : K) : (Q s).coeff 3 = 40*a3 s := by
    simp only [Q,F,coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num
  rintro (e|e)
  · have h0 := congrArg (fun p : K[X] => p.eval (0:K)) e
    change (Q (-h)).eval 0 = (Q h).eval 0 at h0
    rw [construction,construction] at h0
    apply pow_ne_zero 5 hh
    linear_combination 3*h0/5
  · have h0 := congrArg (fun p : K[X] => p.coeff 3) e
    change (Q (-h)).coeff 3 = ((Q h).comp (-X)).coeff 3 at h0
    rw [c] at h0
    simp only [Q,F, add_comp, mul_comp, pow_comp, X_comp, C_comp,
      show (-X : K[X])^6 = X^6 by ring,show (-X : K[X])^4 = X^4 by ring,
      show (-X : K[X])^3 = -X^3 by ring,show (-X : K[X])^2 = X^2 by ring, coeff_neg,
      coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h0
    apply hs
    norm_num [a3,show (-X : K[X])^3 = -X^3 by ring] at h0
    linear_combination 27*h0/10

end Positions
