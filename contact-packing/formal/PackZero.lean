import PackDegree

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

-- At L = t = 0 we can lift through every nonzero scalar up to n.
theorem flat_case {n : ℕ} (hv : Valid F n) (s : Finset F) (Z : F[X])
    (hz : Z ≠ 0) (he : Z.natDegree = 2*n+1) (h : Z.derivative = 0)
    (ha : lin s ∣ Z) : s.card ≤ 1 := by
  have go (i : ℕ) (hi : i ≤ n) : lin s^(i+1) ∣ Z := by
    induction i with
    | zero => simpa using ha
    | succ j ih =>
      apply lift_power s Z 0 0 j (hv.nz (by omega) hi) _ (ih (by omega))
      simp [h]
  have hb := natDegree_le_of_dvd (go n le_rfl) hz
  rw [natDegree_pow,lin_degree,he] at hb
  by_contra! hh
  have hx := Nat.mul_le_mul_left (n+1) (show 2 ≤ s.card by omega)
  omega

theorem zero_w [IsAlgClosed F] {n : ℕ} (hn : 5 ≤ n) (hv : Valid F n)
    (P : F[X]) (hp : P ≠ 0)
    (h2 : ∀ a ∈ sites P, P.derivative.derivative.eval a ≠ 0)
    (m : F) (hl : L 0 m ≠ 0) (B D : F[X]) (hb : 0 < B.natDegree)
    (he : P = lin (sites P)^2 * B) (hd : H P 0 = lin (sites P)^5 * D) :
    W B D 0 m ≠ 0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root B (natDegree_pos_iff_degree_pos.mp hb).ne'
  change B.eval a = 0 at ha
  have hz : P.eval a = 0 := by
    calc
      _ = (lin (sites P)^2*B).eval a := congrArg (eval a) he
      _ = _ := by rw [eval_mul,ha,mul_zero]
  have h1 : P.derivative.eval a ≠ 0 := by
    intro h1
    have hsite := (mem_sites hp a).mpr ⟨hz,h1⟩
    have h0 := (lin_eval _ _).mpr hsite
    apply h2 a hsite
    calc
      _ = ((lin (sites P)^2*B).derivative.derivative).eval a :=
        congrArg (fun p : F[X] => p.derivative.derivative.eval a) he
      _ = _ := by simp [pow_two,derivative_mul,h0,ha]
  have hB : B.derivative.eval a ≠ 0 := by
    intro hh
    apply h1
    calc
      _ = ((lin (sites P)^2*B).derivative).eval a :=
        congrArg (fun p : F[X] => p.derivative.eval a) he
      _ = _ := by simp [derivative_mul,hh,ha]
  have hD : D.eval a ≠ 0 := by
    intro hh
    have e := congrArg (eval a) hd
    simp [H,hz,hh,h1] at e
  have hL : (L 0 m).eval a ≠ 0 := by
    have heq : L (0:F) m = C (4+8*m) := by simp [L,map_ofNat]
    rw [heq,eval_C]
    rw [heq] at hl
    exact fun h => hl (by rw [h,map_zero])
  have h3 : (3:F) ≠ 0 := by simpa using hv.nz (k:=3) (by decide) (by omega)
  have h5 : (5:F) ≠ 0 := by simpa using hv.nz (k:=5) (by decide) hn
  have h15 : (15:F) ≠ 0 := by convert mul_ne_zero h3 h5 using 1; norm_num
  intro hw
  have hval := congrArg (eval a) hw
  simp [W,ha,h15,hL,hB,hD] at hval

end Packing
