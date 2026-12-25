import Census
import Prefix

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Sextic

/-- Equation (3) of T1, with denominators cleared. Compare Jin, Proposition A.7.
This proof specialises the actual sextic heat discriminant of paper ten. -/
theorem even_record (b d : ℂ) :
    9 * record (F 0 0 b 0 d) = ap b d * (bp b d)^2 := by
  apply Polynomial.funext
  intro x
  rw [record_F]
  simp [evalA,evalB,origin,block,U,V,rho,
    r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15]
  ring

def times (b d : ℂ) := (record (F 0 0 b 0 d)).roots

theorem multiplicity_transfer {b d t : ℂ} (p : ℂ[X]) (e : 9 * p = ap b d * (bp b d)^2)
    (h : Usable b d t) : p.roots.count t = 2 := by
  have hA : ¬(ap b d).IsRoot t := by rw [IsRoot.def,evalA]; exact h.2.1
  have hne : ap b d ≠ 0 := by intro e; apply hA; simp [e]
  have hn := nzB b d
  have nz : ap b d * (bp b d)^2 ≠ 0 := mul_ne_zero hne (pow_ne_zero 2 hn)
  have hn' : 9 * p ≠ 0 := by rw [e]; exact nz
  have h9 : ¬(9 : ℂ[X]).IsRoot t := by simp [IsRoot.def]
  have hr := congrArg (rootMultiplicity t) e
  rw [rootMultiplicity_mul hn',rootMultiplicity_mul nz,rootMultiplicity_eq_zero h9,
    rootMultiplicity_eq_zero hA,pow_two, rootMultiplicity_mul (mul_ne_zero hn hn),
    usable_order h] at hr
  rw [count_roots]
  simpa only [Nat.zero_add] using hr

theorem two_times {b d t : ℂ} (h : Usable b d t) :
    (times b d).count t = 2 :=
  multiplicity_transfer _ (even_record b d) h

end Timing
