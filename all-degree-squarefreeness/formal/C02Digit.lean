import C01Origin

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

def Dig.divides (a : Dig) (p n : ℕ) : Bool :=
  decide (natural n 1 < 2^a.s) && check p a.s a.c a.m (natural n (2^a.s))

lemma Dig.take {a : Dig} {p n : ℕ} (d : a.divides p n = true) :
    ∃ g : ℕ[X], origin n = C p * g := by
  simp only [divides,Bool.and_eq_true,decide_eq_true_eq] at d
  apply quotient (B:=2^a.s)
  · rw [evalOrigin];exact d.1
  rw [evalOrigin]
  exact sound d.2

def Dig.ok (a : Dig) (p n : ℕ) : Bool :=
  a.divides p n && a.divides p (n-1) && a.divides p (n-2) &&
  decide (a.pack p n 1 < 2^a.s) && check p a.s a.c a.m (a.pack p n (2^a.s))

theorem Dig.proves (a : Dig) {p n : ℕ} [hp : Fact p.Prime]
    (h : a.ok p n = true) : SecondDigit p n := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨G,g⟩ := Dig.take h.1.1.1.1
  obtain ⟨H,t⟩ := Dig.take h.1.1.1.2
  obtain ⟨J,j⟩ := Dig.take h.1.1.2
  refine ⟨remap G,remap H,remap J,liftIntegral g,liftIntegral t,liftIntegral j,?_⟩
  intro w nw gw hw
  rw [liftedEval] at gw hw
  have e := a.eval hp.out.pos g t
  have mass : (a.lhs p G H).eval 1 < 2^a.s := (e 1).trans_lt h.1.2
  have d : Clean (2^a.s) p ((a.lhs p G H).eval (2^a.s)) := by
    rw [e]; exact sound h.2
  have r := vanishes p (residue p) (a.lhs p G H)
    (fun i => by rw [← read _ mass];exact d i) w
  have z := redUnit (p:=p) (j:=p-1) (by have := hp.out.one_lt;omega)
    (by have := hp.out.one_lt;omega)
  simp only [lhs,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,gw,hw,
    zero_mul,zero_add] at r
  exact mul_ne_zero z (pow_ne_zero _ nw) r

end
end CubicHeat.Cert
