import Rows

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]

set_option maxHeartbeats 20000000

def p0 (u a b c d : K) : K[X] :=
  C (f00 u a b c d)

def p1 (u a b c d : K) : K[X] :=
  C (f10 u a b c d) +
  C (f11 u a b c d) * X^1

def p2 (u a b c d : K) : K[X] :=
  C (f20 u a b c d) +
  C (f21 u a b c d) * X^1 +
  C (f22 u a b c d) * X^2

def p3 (u a b c d : K) : K[X] :=
  C (f30 u a b c d) +
  C (f31 u a b c d) * X^1 +
  C (f32 u a b c d) * X^2 +
  C (f33 u a b c d) * X^3

def p4 (u a b c d : K) : K[X] :=
  C (f40 u a b c d) +
  C (f41 u a b c d) * X^1 +
  C (f42 u a b c d) * X^2 +
  C (f43 u a b c d) * X^3 +
  C (f44 u a b c d) * X^4

def p5 (u a b c d : K) : K[X] :=
  C (f50 u a b c d) +
  C (f51 u a b c d) * X^1 +
  C (f52 u a b c d) * X^2 +
  C (f53 u a b c d) * X^3 +
  C (f54 u a b c d) * X^4 +
  C (f55 u a b c d) * X^5

def p6 (u a b c d : K) : K[X] :=
  C (f60 u a b c d) +
  C (f61 u a b c d) * X^1 +
  C (f62 u a b c d) * X^2 +
  C (f63 u a b c d) * X^3 +
  C (f64 u a b c d) * X^4 +
  C (f65 u a b c d) * X^5 +
  C (f66 u a b c d) * X^6

variable (u a b c d : K)

theorem step5 :
    C ((f55 u a b c d)^2) * p6 u a b c d =
      C ((f66 u a b c d)^2) * p4 u a b c d + p5 u a b c d *
        (C (f66 u a b c d * f55 u a b c d) * X + C (f65 u a b c d * f55 u a b c d - f66 u a b c d * f54 u a b c d)) := by
  simp only [p6, p5, p4, f40, f41, f42, f43, f44, f50, f51, f52, f53, f54, f55, f60, f61, f62, f63, f64, f65, f66, map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, map_zero]
  grind only

theorem step4 :
    C ((f44 u a b c d)^2) * p5 u a b c d =
      C ((f55 u a b c d)^2) * p3 u a b c d + p4 u a b c d *
        (C (f55 u a b c d * f44 u a b c d) * X + C (f54 u a b c d * f44 u a b c d - f55 u a b c d * f43 u a b c d)) := by
  simp only [p5, p4, p3, f30, f31, f32, f33, f40, f41, f42, f43, f44, f50, f51, f52, f53, f54, f55, map_mul, map_pow, map_add, map_sub, map_ofNat, map_zero]
  grind only

theorem step3 :
    C ((f33 u a b c d)^2) * p4 u a b c d =
      C ((f44 u a b c d)^2) * p2 u a b c d + p3 u a b c d *
        (C (f44 u a b c d * f33 u a b c d) * X + C (f43 u a b c d * f33 u a b c d - f44 u a b c d * f32 u a b c d)) := by
  simp only [p4, p3, p2, f20, f21, f22, f30, f31, f32, f33, f40, f41, f42, f43, f44, map_mul, map_pow, map_add, map_sub, map_ofNat]
  grind only

theorem step2 :
    C ((f22 u a b c d)^2) * p3 u a b c d =
      C ((f33 u a b c d)^2) * p1 u a b c d + p2 u a b c d *
        (C (f33 u a b c d * f22 u a b c d) * X + C (f32 u a b c d * f22 u a b c d - f33 u a b c d * f21 u a b c d)) := by
  simp only [p3, p2, p1, f10, f11, f20, f21, f22, f30, f31, f32, f33, map_mul, map_pow, map_add, map_sub, map_ofNat]
  grind only

def minor (u a b c d : K) : K :=
  5598720000*u^11 - 11197440000*u^8*a^2 + 22394880000*u^8*d - 268738560000*u^7*a*c - 201553920000*u^7*b^2 + 906992640000*u^6*a^2*b - 134369280000*u^6*b*d + 67184640000*u^6*c^2 - 179159040000*u^5*a^2*d - 403107840000*u^5*a*b*c - 100776960000*u^5*b^3 - 906992640000*u^5*a^4 - 212751360000*u^5*d^2 - 134369280000*u^4*a^3*c + 2519424000000*u^4*a^2*b^2 + 1007769600000*u^4*b^2*d + 1612431360000*u^4*b*c^2 - 403107840000*u^4*a*c*d + 1142138880000*u^3*a^2*b*d - 6449725440000*u^3*a*b^2*c - 5072440320000*u^3*a^4*b + 2284277760000*u^3*a^2*c^2 + 2049131520000*u^3*b*d^2 + 940584960000*u^3*c^2*d + 151165440000*u^3*b^4 - 6046617600000*u^2*a^3*b*c + 2720977920000*u^2*a^2*b^3 - 2015539200000*u^2*a*b*c*d - 4434186240000*u^2*b^3*d - 3224862720000*u^2*a^4*d - 2732175360000*u^2*a^2*d^2 - 604661760000*u^2*b^2*c^2 + 1209323520000*u^2*a^6 - 268738560000*u^2*d^3 + 4837294080000*u*a^5*c - 806215680000*u*a^4*b^2 + 6248171520000*u*a^2*b^2*d + 5912248320000*u*a*c*d^2 - 4232632320000*u*b^2*d^2 + 2821754880000*u*a^2*b*c^2 - 11690127360000*u*a*b^3*c + 4534963200000*u*b^5 - 1209323520000*u*b*c^2*d - 1612431360000*u*c^4 + 2149908480000*u*a^3*c*d + 1612431360000*a^4*c^2 - 4299816960000*a^2*c^2*d - 4837294080000*a*b^2*c*d + 2015539200000*a^2*b^4 + 6046617600000*b^4*d - 5106032640000*a^4*b*d - 1612431360000*a^3*b^2*c - 537477120000*a^2*b*d^2 + 6449725440000*a*b*c^3 - 4837294080000*b^3*c^2 - 1612431360000*a^6*b + 806215680000*b*d^3 - 1612431360000*c^2*d^2

lemma low_minor : f11 u a b c d * f20 u a b c d - f10 u a b c d * f21 u a b c d = f22 u a b c d * minor u a b c d := by
  unfold f11 f20 f10 f21 f22 minor
  grind only

lemma high_minor : f11 u a b c d * minor u a b c d + f10 u a b c d ^ 2 = f22 u a b c d * f00 u a b c d := by
  simp only [f11, f10, f22, f00, minor, recVal, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
  grind only

theorem step1 :
    C ((f11 u a b c d)^2) * p2 u a b c d =
      C ((f22 u a b c d)^2) * p0 u a b c d + p1 u a b c d *
        (C (f22 u a b c d * f11 u a b c d) * X + C (f21 u a b c d * f11 u a b c d - f22 u a b c d * f10 u a b c d)) := by
  have hl := congrArg (C : K →+* K[X]) (low_minor u a b c d)
  have hh := congrArg (C : K →+* K[X]) (high_minor u a b c d)
  simp only [p2,p1,p0,map_mul,map_sub,map_add,map_pow] at hl hh ⊢
  linear_combination C (f11 u a b c d) * hl + C (f22 u a b c d) * hh

end Sextic
