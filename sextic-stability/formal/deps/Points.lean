import Rows
import Mathlib.Tactic.IntervalCases

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

/-- Actual centred monic sextics, not assumed to be in a special family. -/
def Sext (p : K[X]) : Prop := p.Monic ∧ p.natDegree = 6 ∧ p.coeff 5 = 0

def Mirrors (p q : K[X]) : Prop := q = p ∨ q = p.comp (-X)

theorem sext_F (t a b c d : K) : Sext (F t a b c d) := by
  refine ⟨(shape ..).1, (shape ..).2, ?_⟩
  simp only [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

theorem expand (p : K[X]) (hp : Sext p) :
    p = X^6 + C (p.coeff 4)*X^4 + C (p.coeff 3)*X^3 +
      C (p.coeff 2)*X^2 + C (p.coeff 1)*X + C (p.coeff 0) := by
  have h6 : p.coeff 6 = 1 := hp.2.1 ▸ hp.1.coeff_natDegree
  have h5 := hp.2.2
  ext i
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  by_cases hi : 6 < i
  · have hz := coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < i by rw [hp.2.1]; exact hi)
    split_ifs <;> first | omega | simp [hz]
  · have hi' : i ≤ 6 := by omega
    interval_cases i <;> norm_num [h5, h6]

variable [CharZero K]

theorem exists_F {p : K[X]} (hp : Sext p) : ∃ t a b c d, p = F t a b c d := by
  let t := p.coeff 4 / 15
  let a := p.coeff 3 / 40
  let b := (p.coeff 2 - 45*t^2)/90
  let c := (p.coeff 1 - 120*a*t)/144
  let d := (p.coeff 0 - 15*t^3 - 90*b*t - 40*a^2)/120
  refine ⟨t,a,b,c,d,?_⟩
  have ht : 15*t = p.coeff 4 := by unfold t; ring
  have ha : 40*a = p.coeff 3 := by unfold a; ring
  have hb : 45*t^2 + 90*b = p.coeff 2 := by unfold b; ring
  have hc : 120*a*t + 144*c = p.coeff 1 := by unfold c; ring
  have hd : 15*t^3 + 90*b*t + 40*a^2 + 120*d = p.coeff 0 := by unfold d; ring
  rw [F,ht,ha,hb,hc,hd]
  exact expand p hp

omit [CharZero K] in
theorem flip (t a b c d : K) :
    (F t a b c d).comp (-X) = F t (-a) b (-c) d := by
  simp only [F, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_add, map_mul, map_neg, map_pow]
  ring

theorem unique_F {t a b c d T A B E D : K} (e : F t a b c d = F T A B E D) :
    t = T ∧ a = A ∧ b = B ∧ c = E ∧ d = D := by
  have h := fun i => congrArg (fun p : K[X] => p.coeff i) e
  have h4 := h 4
  have h3 := h 3
  have h2 := h 2
  have h1 := h 1
  have h0 := h 0
  simp only [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h4 h3 h2 h1 h0
  norm_num at h4 h3 h2 h1 h0
  have ht : t = T := h4
  have ha : a = A := h3
  subst T A
  have hb : b = B := by linear_combination h2 / 90
  have hc : c = E := by linear_combination h1 / 144
  subst B E
  have hd : d = D := by linear_combination h0 / 120
  exact ⟨rfl,rfl,rfl,rfl,hd⟩

end Sextic
