import PackBase

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

def ode (P : F[X]) (t m : F) :=
  P.derivative.derivative.derivative + 3*C t*P.derivative.derivative +
    4*X*P.derivative - 4*C m*P

def H (P : F[X]) (t : F) :=
  2*P*P.derivative.derivative - P.derivative^2 + 2*C t*P*P.derivative +
    (4*X-2*(C t)^2)*P^2

def L (t m : F) : F[X] := 4+8*C m+8*C t*X-4*(C t)^3

theorem identity (P : F[X]) (t m : F) :
    (H P t).derivative + 2*C t*H P t - L t m*P^2 = 2*P*ode P t m := by
  unfold H L ode
  simp only [map_add,map_sub,derivative_mul,derivative_C,derivative_X,
    derivative_pow,derivative_ofNat,map_natCast]
  ring

theorem factor_sites (P : F[X]) (hp : P ≠ 0) :
    ∃ B : F[X], P = lin (sites P)^2 * B := by
  obtain ⟨D,hd⟩ := lin_dvd (s := sites P) (R := P) fun a ha =>
    ((mem_sites hp a).mp ha).1
  have hdiv : lin (sites P) ∣ D := by
    apply lin_dvd
    intro a ha
    have e := ((mem_sites hp a).mp ha).2
    have z := (lin_eval _ _).mpr ha
    rw [hd,derivative_mul,eval_add,eval_mul,eval_mul,z,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (lin_simple _ ha)
  obtain ⟨B,hB⟩ := hdiv
  exact ⟨B,by calc
    P = lin (sites P) * (lin (sites P) * B) := hd.trans (congrArg (fun d => lin (sites P) * d) hB)
    _ = _ := by ring⟩

-- Divide the boundary identity by one less copy of A than is known in H.
theorem lift_power (s : Finset F) (Z T V : F[X]) (j : ℕ)
    (hj : ((j+1:ℕ) : F) ≠ 0)
    (eq : Z.derivative + T*Z = lin s^(j+1) * V)
    (hz : lin s^(j+1) ∣ Z) : lin s^(j+2) ∣ Z := by
  obtain ⟨U,hu⟩ := hz
  rw [hu,derivative_mul,derivative_pow,Nat.add_sub_cancel] at eq
  have he : C ((j+1:ℕ) : F)* (lin s).derivative*U +
      lin s*(U.derivative + T*U) = lin s*V := by
    apply mul_left_cancel₀ (pow_ne_zero j (lin_monic s).ne_zero)
    rw [pow_succ] at eq
    convert eq using 1 <;> ring
  have hd : lin s ∣ U := by
    apply lin_dvd
    intro a ha
    have e := congrArg (eval a) he
    simp only [eval_add,eval_mul,eval_C,(lin_eval _ _).mpr ha,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hj (lin_simple _ ha))
  rw [hu, pow_succ (lin s) (j+1)]
  exact mul_dvd_mul_left _ hd

theorem fifth {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n)
    (P : F[X]) (t m : F) (ho : ode P t m = 0)
    (s : Finset F) (B : F[X]) (hp : P = lin s ^ 2 * B) :
    ∃ D : F[X], H P t = lin s ^ 5 * D ∧
      5*(lin s).derivative*D + lin s*D.derivative + 2*C t*lin s*D = L t m * B^2 := by
  have e : (H P t).derivative + 2*C t * H P t = lin s^4 * (L t m*B^2) := by
    have he := identity P t m
    rw [ho,mul_zero,sub_eq_zero] at he
    rw [he,hp]
    ring
  have start : lin s ^ 1 ∣ H P t := by
    rw [pow_one]
    apply lin_dvd
    intro a ha
    have z := (lin_eval _ _).mpr ha
    simp [H,hp,derivative_mul,derivative_pow,z]
  have go (j : ℕ) (hj : j < 4) (hz : lin s^(j+1) ∣ H P t) :
      lin s^(j+2) ∣ H P t := by
    obtain ⟨V,hV⟩ := (pow_dvd_pow (lin s) (show j+1 ≤ 4 by omega)).trans
      (dvd_mul_right (lin s^4) (L t m * B^2))
    exact lift_power s _ (2*C t) V j (hv.nz (by omega) (by omega)) (e.trans hV) hz
  obtain ⟨D,hd⟩ := go 3 (by decide) (go 2 (by decide) (go 1 (by decide) (go 0 (by decide) start)))
  refine ⟨D,hd,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 (lin_monic s).ne_zero)
  rw [hd,derivative_mul,derivative_pow] at e
  simp only [map_natCast] at e
  norm_num at e
  convert e using 1
  ring

end Packing
