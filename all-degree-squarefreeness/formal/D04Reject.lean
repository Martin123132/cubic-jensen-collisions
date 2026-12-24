import D03Rescue125

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

local instance prime113 : Fact (Nat.Prime 113) := ⟨by decide⟩

lemma mod113 {m : ℕ} (h : 113 ∣ app 79 0 m) :
    model ((79 : ℕ) : Res 113) 0 m = 0 := by
  have eq := appMap (Nat.castRingHom (Res 113)) 79 0 m
  rw [map_zero,toModel] at eq
  change (↑(app (79:ℕ) 0 m) : Res 113) = model ((79:ℕ) : Res 113) 0 m at eq
  rw [← eq]
  obtain ⟨k,b⟩ := h
  rw [b,Nat.cast_mul,show ((113 : ℕ) : Res 113) = 0 from residue 113,zero_mul]

theorem reject113 : ¬ Rescue 113 125 := by
  intro r
  have a : 113 ∣ (values 79 0 11).1 ∧ 113 ∣ (values 79 0 11).2.1 := by decide +kernel
  rw [values_eq] at a
  apply redUnit (p:=113) (j:=79) (by decide) (by decide)
  apply r.origin
  change test 12 ((79:ℕ) : Res 113) 0
  exact ⟨mod113 a.2,by rw [mod113 (m:=11) a.1,mul_zero]⟩

end
end CubicHeat.Cert
