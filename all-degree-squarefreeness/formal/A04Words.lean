import A03Reflect

namespace CubicHeat.Cert
noncomputable section
open Polynomial

/-- A word stores up to 2^d coefficients written in base b. -/
def expand (b t : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v%b
  | d+1, v => expand b t d v + t^(2^d) * expand b t d (v / b^(2^d))

def word (b : ℕ) : ℕ → ℕ → ℕ[X]
  | 0, v => C (v%b)
  | d+1, v => word b d v + X^(2^d) * word b d (v / b^(2^d))

theorem wordRead (b t d v : ℕ) : (word b d v).eval t = expand b t d v := by
  induction d generalizing v with
  | zero => simp [word,expand]
  | succ d ih =>
    rw [word,expand,eval_add,eval_mul,eval_pow,eval_X,ih,ih]

def rows (b d : ℕ) : List ℕ → ℕ[X][X]
  | [] => 0
  | v::vs => C (word b d v) + X * rows b d vs

def scan (b d x u : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::vs => expand b u d v + x * scan b d x u vs

lemma rowRead (b d x u : ℕ) (l : List ℕ) :
    atTwo x u (rows b d l) = scan b d x u l := by
  rw [asNat]
  induction l with
  | nil => simp [rows,scan]
  | cons v vs ih =>
    rw [rows,scan,Polynomial.map_add,map_C,Polynomial.map_mul,map_X,
      eval_add,eval_C,coe_evalRingHom,eval_mul,eval_X,ih,wordRead]

def check (p s c m n : ℕ) : Bool :=
  decide (1 < 2^s) && decide (c < 2^s) && decide (p*c < 2^s) &&
    (p * ((n/p) &&& mask (2^s) c m) == n)

theorem sound {p s c m n : ℕ} (a : check p s c m n = true) : Clean (2^s) p n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact masked a.1.1.1 a.1.1.2 a.1.2 a.2

end
end CubicHeat.Cert
