import A04Words
import L16Combined

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

def app {S : Type*} [CommSemiring S] (x u : S) : ℕ → S
  | 0 => 1
  | 1 => x
  | 2 => x^2 + u
  | i+3 => x * app x u (i+2) + ((i:S)+2)*u*app x u (i+1) +
    ((i:S)+2)*(i+1)*app x u i

lemma appMap {S K : Type*} [CommSemiring S] [CommSemiring K]
    (f : S →+* K) (x u : S) (n : ℕ) : f (app x u n) = app (f x) (f u) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [app]
    | i+3 =>
      rw [app,app]
      simp only [map_add,map_mul,map_one,map_ofNat,map_natCast,ih (i+2) (by omega),
        ih (i+1) (by omega),ih i (by omega)]

lemma toModel {K : Type*} [CommRing K] (x u : K) (n : ℕ) :
    app x u n = model x u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [app,model]
    | i+3 => rw [app,model,ih (i+2) (by omega),ih (i+1) (by omega),ih i (by omega)]

/-- Single pass on natural numbers, avoiding ternary recursion in the kernel. -/
def values (x w : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, x, x*x+w)
  | i+1 =>
    let v := values x w i
    (v.2.1,v.2.2,x*v.2.2 + (i+2)*w*v.2.1 + (i+2)*(i+1)*v.1)

theorem values_eq (x w n : ℕ) :
    values x w n = (app x w n, app x w (n+1), app x w (n+2)) := by
  induction n with
  | zero => simp [values,app,sq]
  | succ n ih =>
    rw [values,ih]
    simp only [app.eq_4,Nat.cast_id]

lemma residue (p : ℕ) [Fact p.Prime] : (p:Res p) = 0 := by
  rw [← map_natCast (reduce p)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show ‖((p:disk p).val)‖ < 1 by
    simpa using Global.normP p)

structure Low where
  b : ℕ
  d : ℕ
  s : ℕ
  r : ℕ
  m : ℕ
  c : ℕ
  u : List ℕ
  v : List ℕ
  z : ℕ

def Low.expr (a : Low) (n : ℕ) : ℕ[X][X] :=
  X + C (X * word a.b a.d a.z) +
    rows a.b a.d a.u * app (X:ℕ[X][X]) (C X) (n+1) +
    rows a.b a.d a.v * app (X:ℕ[X][X]) (C X) n

def Low.val (a : Low) (n x w : ℕ) :=
  let t := values x w n
  x + w*expand a.b w a.d a.z + scan a.b a.d x w a.u * t.2.1 +
    scan a.b a.d x w a.v * t.1

lemma atX {K : Type*} [CommSemiring K] (x w : K) : atTwo x w X = x := by
  change eval₂ (eval₂RingHom (Nat.castRingHom K) w) x X = x
  rw [eval₂_X]

lemma atC {K : Type*} [CommSemiring K] (x w : K) (f : ℕ[X]) :
    atTwo x w (C f) = f.eval₂ (Nat.castRingHom K) w := by
  change eval₂ (eval₂RingHom (Nat.castRingHom K) w) x (C f) = _
  rw [eval₂_C]
  rfl

lemma Low.read (a : Low) (n x w : ℕ) : atTwo x w (a.expr n) = a.val n x w := by
  unfold Low.expr Low.val
  rw [values_eq,map_add,map_add,map_add,
    map_mul (atTwo x w) (rows _ _ a.u),map_mul (atTwo x w) (rows _ _ a.v),atX,atC,rowRead,rowRead,
    appMap (atTwo x w) (X:ℕ[X][X]) (C X) (n+1),appMap (atTwo x w) (X:ℕ[X][X]) (C X) n,atX,atC,eval₂_X]
  have h : Nat.castRingHom ℕ = RingHom.id ℕ := Subsingleton.elim _ _
  rw [h]
  change x+(X*word a.b a.d a.z).eval w+_+_ = _
  rw [eval_mul,eval_X,wordRead]

end
end CubicHeat.Cert
