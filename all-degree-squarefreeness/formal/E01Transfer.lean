import C02Digit

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

/-- Columns of a spatial-origin transfer, in ascending order of the initial indices. -/
abbrev Vec := ℕ × ℕ × ℕ
abbrev Mat := Vec × Vec × Vec

def act (M : Mat) (v : Vec) : Vec :=
  (M.1.1*v.1 + M.2.1.1*v.2.1 + M.2.2.1*v.2.2,
   M.1.2.1*v.1 + M.2.1.2.1*v.2.1 + M.2.2.2.1*v.2.2,
   M.1.2.2*v.1 + M.2.1.2.2*v.2.1 + M.2.2.2.2*v.2.2)

def comp (M N : Mat) : Mat := (act M N.1,act M N.2.1,act M N.2.2)

lemma act_comp (M N : Mat) (v : Vec) : act (comp M N) v = act M (act N v) := by
  simp only [comp,act,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def step (t i : ℕ) : Mat := ((0,0,(i+2)*(i+1)), (1,0,(i+2)*t), (0,1,0))

def skip : Mat := ((1,0,0),(0,1,0),(0,0,1))

def block (t : ℕ) : ℕ → ℕ → ℕ → Mat
  | 0, i, n => if n=0 then skip else step t i
  | d+1, i, n =>
    if n=0 then skip else
    let h := n/2
    comp (block t d (i+h) (n-h)) (block t d i h)

theorem run (t d n i : ℕ) (h : n ≤ 2^d) :
    act (block t d i n) (values 0 t i) = values 0 t (i+n) := by
  induction d generalizing i n with
  | zero =>
    rw [pow_zero] at h
    interval_cases n
    · simp [block,act,skip]
    simp only [block,show ¬1=0 by decide,ite_false,step,values,act]
    simp [add_comm]
  | succ d ih =>
    rw [block]
    split
    · subst n; simp [act,skip]
    rw [pow_succ] at h
    dsimp only
    rw [act_comp,ih (n/2) i (by omega),ih (n-n/2) (i+n/2) (by omega)]
    congr 1
    omega

def fast (t d n : ℕ) := act (block t d 0 n) (1,0,t)

theorem fastEq (t d n : ℕ) (h : n ≤ 2^d) :
    fast t d n = (natural n t,natural (n+1) t,natural (n+2) t) := by
  have v := run t d n 0 h
  rw [zero_add,values] at v
  simp only [zero_mul,zero_add] at v
  rw [fast,v,values_eq,natural,natural,natural,values_eq,values_eq,values_eq]

end
end CubicHeat.Cert
