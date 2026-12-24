import B01Model

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

def Low.ok (a : Low) (p n : ℕ) : Bool :=
  let B := 2^a.s
  decide (a.val n 1 1 < B) &&
  decide (a.val n 1 B < B^a.r) &&
  check p a.s a.c a.m (a.val n (B^a.r) B)

variable {p n : ℕ} [Fact p.Prime]

theorem Low.solve (a : Low) (pr : 1 ≤ n+1) (lt : n+1 < p)
    (h : a.ok p n = true) (x w : Res p) (ht : test (n+1) x w) :
    x + w * (word a.b a.d a.z).eval₂ (Nat.castRingHom (Res p)) w = 0 := by
  simp only [Low.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have z := reflect (p:=p) (B:=2^a.s) (r:=a.r) (residue p) (a.expr n) (by positivity)
    (by rw [Low.read];exact h.1.1) (by rw [Low.read];exact h.1.2)
    (by rw [Low.read];exact sound h.2) x w
  have e : model x w n = 0 := (mul_eq_zero.mp ht.2).resolve_left (redUnit pr lt)
  rw [Low.expr,map_add,map_add,map_add,
    map_mul (atTwo x w) (rows _ _ a.u),map_mul (atTwo x w) (rows _ _ a.v),atX,atC,appMap (atTwo x w) (X:ℕ[X][X]) (C X) (n+1),appMap (atTwo x w) (X:ℕ[X][X]) (C X) n,atX,atC,
    eval₂_X,toModel,toModel,ht.1,e,mul_zero,mul_zero,add_zero,add_zero,
    eval₂_mul,eval₂_X] at z
  exact z

theorem Low.proves (a : Low) (lt : n+1 < p) (h : a.ok p n = true) :
    SimpleRow p (n+1) ∧ (∀ x : Res p, test (n+1) x 0 → x=0) := by
  have r := a.solve (by omega) lt h
  constructor
  · intro x y w i j
    exact add_right_cancel ((r x w i).trans (r y w j).symm)
  · intro x i
    simpa using r x 0 i

end
end CubicHeat.Cert
