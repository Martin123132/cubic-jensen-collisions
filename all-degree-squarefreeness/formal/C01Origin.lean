import B01Model

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

def origin (n : ℕ) : ℕ[X] := app 0 X n

def natural (n t : ℕ) := (values 0 t n).1

theorem evalOrigin (n t : ℕ) : (origin n).eval t = natural n t := by
  change evalRingHom t (app 0 X n) = _
  rw [appMap,map_zero,coe_evalRingHom,eval_X,natural,values_eq]

def remap (f : ℕ[X]) := f.map (Nat.castRingHom ℤ)

theorem liftIntegral {n p : ℕ} {g : ℕ[X]} (e : origin n = C p*g) :
    Divide p n (remap g) := by
  have t := congrArg (mapRingHom (Nat.castRingHom ℤ)) e
  rw [origin,appMap,map_zero, map_mul] at t
  change app (0:ℤ[X]) (Polynomial.map (Nat.castRingHom ℤ) X) n =
    Polynomial.map (Nat.castRingHom ℤ) (C p) * remap g at t
  rw [map_X,map_C,toModel] at t
  rw [show (Nat.castRingHom ℤ) p = (p:ℤ) from rfl, map_natCast] at t
  exact t

lemma liftedEval {K : Type*} [CommRing K] (w : K) (g : ℕ[X]) :
    (remap g).eval₂ (Int.castRingHom K) w = g.eval₂ (Nat.castRingHom K) w := by
  rw [remap,eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

structure Dig where
  b : ℕ
  d : ℕ
  s : ℕ
  m : ℕ
  c : ℕ
  e : ℕ
  v : ℕ
  z : ℕ

def Dig.lhs (a : Dig) (p : ℕ) (G H : ℕ[X]) : ℕ[X] :=
  G*word a.b a.d a.v + H*word a.b a.d a.z + C (p-1)*X^a.e

def Dig.pack (a : Dig) (p n t : ℕ) :=
  natural n t / p * expand a.b t a.d a.v +
  natural (n-1) t / p * expand a.b t a.d a.z + (p-1)*t^a.e

lemma Dig.eval (a : Dig) {p n : ℕ} (pos : 0 < p) {G H : ℕ[X]}
    (g : origin n = C p*G) (h : origin (n-1) = C p*H) (t : ℕ) :
    (a.lhs p G H).eval t = a.pack p n t := by
  rw [lhs,pack,← evalOrigin,← evalOrigin,g,h]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,wordRead,Nat.mul_div_cancel_left _ pos]

end
end CubicHeat.Cert
