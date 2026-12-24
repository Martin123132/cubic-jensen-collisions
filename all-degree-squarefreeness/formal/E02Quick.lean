import E01Transfer

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

def Dig.view (a : Dig) (p x : ℕ) (v : Vec) : ℕ :=
  v.2.2 / p * expand a.b x a.d a.v + v.2.1 / p * expand a.b x a.d a.z +
  (p-1)*x^a.e

def Dig.quick (a : Dig) (p d n : ℕ) : Bool :=
  let t := 2^a.s
  let mass := fast 1 d n
  let vals := fast t d n
  let guard (x y : ℕ) := decide (x < t) && check p a.s a.c a.m y
  guard mass.2.2 vals.2.2 && guard mass.2.1 vals.2.1 && guard mass.1 vals.1 &&
    decide (a.view p 1 mass < t) && check p a.s a.c a.m (a.view p t vals)

theorem Dig.quickEq (a : Dig) (p d n : ℕ) (h : n ≤ 2^d) :
    a.quick p d n = a.ok p (n+2) := by
  simp only [quick,fastEq _ _ _ h,view,ok,divides,pack,Nat.add_sub_cancel,show n+2-1=n+1 by omega]

end
end CubicHeat.Cert
