import D05Cubed

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open LiftBridge

local instance prime67 : Fact (Nat.Prime 67) := ⟨by decide⟩
local notation "K" => PadicAlgCl 67

lemma norm67 (u : disk 67) (e : u^3=((34:ℕ):disk 67)) (h : ‖u.val‖=1) (i : ℕ)
    (d : 67^2 ∣ (tilted 34 i).1) : ‖value i 0 u.val‖ < ‖(67:K)‖ := by
  have s := (tilted_eq u 34 e i).1
  unfold scaled at s
  have g := congrArg (disk 67).subtype s
  rw [map_natCast,map_mul,map_pow] at g
  change ((tilted 34 i).1:K) = u.val^i * (model (0:disk 67) u i).val at g
  rw [modelValue] at g
  obtain ⟨k,f⟩ := d
  have w := congrArg norm g
  rw [norm_mul,norm_pow,h,one_pow,one_mul] at w
  change ‖((tilted 34 i).1:K)‖ = ‖value i 0 u.val‖ at w
  rw [← w, f,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  have z : ‖((67:ℕ):K)‖ < 1 := normP 67
  apply lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
  have pos : 0 < ‖((67:ℕ):K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by decide))
  rw [sq]
  simpa using mul_lt_mul_of_pos_left z pos

theorem reject67digit : ¬ SecondDigit 67 125 := by
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq ((34:ℕ):K) (show 0<3 by decide)
  have a := congrArg norm e
  rw [norm_pow,primeUnit 67 (by decide : ¬ 67 ∣ 34)] at a
  have h : ‖z‖ = 1 := by
    nlinarith [show 0 < ‖z‖^2 + ‖z‖ + 1 by positivity]
  let u : disk 67 := ⟨z, h.le⟩
  have v : u^3 = ((34:ℕ):disk 67) := by
    apply Subtype.ext
    change (disk 67).subtype (u^3) = (disk 67).subtype (↑(34:ℕ))
    rw [map_pow,map_natCast]
    exact e
  rintro ⟨G,H,_,g,t,_,c⟩
  exact c (reduce 67 u) ((diskUnit u).mpr h)
    (toResidue u g (norm67 u v h 125 tilted67.2)) (toResidue u t (norm67 u v h 124 tilted67.1))

theorem reject67 : ¬ Rescue 67 125 := fun h => reject67digit h.digit

end
end CubicHeat.Cert
