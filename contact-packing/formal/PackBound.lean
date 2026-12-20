import PackZero
import PackFamily

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

theorem bound_core [IsAlgClosed F] {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n)
    (P : F[X]) (hp : P ≠ 0) (deg : P.natDegree = n)
    (hs : ∀ a ∈ sites P, P.derivative.derivative.eval a ≠ 0)
    (t m : F) (ho : ode P t m = 0) :
    8*(sites P).card ≤ 3*n+2 ∧ (t = 0 → 8*(sites P).card ≤ 3*n) := by
  have h4 : (4:F) ≠ 0 := by simpa using hv.nz (k:=4) (by decide) hn
  have hh := highH hp t h4
  rw [deg] at hh
  have hh0 : H P t ≠ 0 := by intro h; rw [h,natDegree_zero] at hh; omega
  obtain ⟨B,hb⟩ := factor_sites P hp
  have hb0 : B ≠ 0 := fun h => hp (hb.trans (by rw [h,mul_zero]))
  have db := congrArg natDegree hb
  rw [natDegree_mul (pow_ne_zero 2 (lin_monic _).ne_zero) hb0,
    natDegree_pow,lin_degree,deg] at db
  obtain ⟨D,hd,he⟩ := fifth hn hv P t m ho (sites P) B hb
  have hd0 : D ≠ 0 := fun h => hh0 (hd.trans (by rw [h,mul_zero]))
  have dd := congrArg natDegree hd
  rw [natDegree_mul (pow_ne_zero 5 (lin_monic _).ne_zero) hd0,
    natDegree_pow,lin_degree,hh] at dd
  by_cases h5 : n < 5
  · omega
  have bpos : 0 < B.natDegree := by omega
  have h2 : (2:F) ≠ 0 := by simpa using hv.nz (k:=2) (by decide) (by omega)
  have h3 : (3:F) ≠ 0 := by simpa using hv.nz (k:=3) (by decide) (by omega)
  obtain ⟨ub,nz,strict⟩ := w_degree B D t m hb0 hd0 bpos h2 h3
  have hw := second_count hn hv P t m ho (sites P) B D hb he
  by_cases ht : t = 0
  · subst t
    by_cases hl : L 0 m = 0
    · have hflat := identity P 0 m
      rw [ho,hl,map_zero,mul_zero,zero_mul,zero_mul,add_zero,sub_zero,mul_zero] at hflat
      have hdiv : lin (sites P) ∣ H P 0 := hd.symm ▸
        dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 5 ≠ 0)) _
      have h := flat_case hv (sites P) _ hh0 hh hflat hdiv
      omega
    have h := natDegree_le_of_dvd hw (zero_w (by omega) hv P hp hs m hl B D bpos hb hd)
    rw [lin_degree] at h
    specialize strict rfl
    omega
  have h := natDegree_le_of_dvd hw (nz ht)
  rw [lin_degree] at h
  exact ⟨by omega,fun h => (ht h).elim⟩

theorem packing [IsAlgClosed F] {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q : F) :
    8*(sites (poly q n)).card ≤ 3*n+2 ∧ (q = 0 → 8*(sites (poly q n)).card ≤ 3*n) := by
  have h3 : (3:F) ≠ 0 := by simpa using hv.nz (k:=3) (by decide) (by omega)
  have h4 : (4:F) ≠ 0 := by simpa using hv.nz (k:=4) (by decide) hn
  have e3 : 3*C (8*q/3) = 8*C q := by
    have e : 3*(8*q/3) = 8*q := by field_simp
    simpa only [map_mul,map_ofNat] using congrArg (C : F →+* F[X]) e
  have e4 : 4*C (1/4:F) = 1 := by
    have e : 4*(1/4:F) = 1 := by field_simp
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : F →+* F[X]) e
  have ho : ode (poly q n) (8*q/3) (n:F) = 0 := by
    have h := equation q (1/4) n
    unfold ode poly
    rw [e3]
    linear_combination 4*h - (CubicAppell.Census.Q q (1/4) n).derivative.derivative.derivative*e4
  have hp := (shape q n).1.ne_zero
  have h := bound_core hn hv _ hp (shape q n).2
    (fun a ha => (mem_sites hp a).mp ha |>.elim (double hn hv q a)) _ _ ho
  exact ⟨h.1,fun hz => h.2 (by rw [hz]; simp)⟩

#print axioms packing
end Packing
