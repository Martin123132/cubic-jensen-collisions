import ColdSigns
import Family

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem cold_rec (j : ℕ) (x : ℝ) : cold (j+3) x =
    x*cold (j+2) x + (((j:ℝ)+2)*(j+1)/4)*cold j x := by
  unfold cold
  rw [P.eq_4]
  simp

theorem cold_origin (n : ℕ) :
    (n%3 = 0 → 0 < cold n 0) ∧ (n%3 ≠ 0 → cold n 0 = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [cold,P]
    | j+3 =>
      rw [cold_rec,zero_mul,zero_add]
      obtain ⟨h1,h2⟩ := ih j (by omega)
      constructor
      · intro e
        exact mul_pos (by positivity) (h1 (by omega))
      · intro e
        rw [h2 (by omega),mul_zero]

theorem cold_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < cold n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [cold,P,hx]
    | j+3 =>
      rw [cold_rec]
      exact add_pos (mul_pos hx (ih (j+2) (by omega))) (mul_pos (by positivity) (ih j (by omega)))

theorem cold_left (n : ℕ) : ∀ᶠ x in 𝓝[<] (0:ℝ),
    (n%3 = 1 → cold n x < 0) ∧ (n%3 ≠ 1 → 0 < cold n x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%3 = 0
    · have ht := ((P (0:ℝ) n).continuous.continuousAt (x := 0)).eventually
        (Ioi_mem_nhds ((cold_origin n).1 he))
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with x h
      exact ⟨fun h' => by omega,fun _ => h⟩
    match n with
    | 0 => omega
    | 1 | 2 =>
      filter_upwards [self_mem_nhdsWithin] with x h
      have hx : x < 0 := h
      norm_num [cold,P,hx,sq_pos_of_ne_zero hx.ne]
    | j+3 =>
      filter_upwards [ih j (by omega),ih (j+2) (by omega),self_mem_nhdsWithin] with x h g hx
      have hneg : x < 0 := hx
      rw [cold_rec]
      constructor
      · intro e
        exact add_neg (mul_neg_of_neg_of_pos hneg (g.2 (by omega)))
          (mul_neg_of_pos_of_neg (by positivity) (h.1 (by omega)))
      · intro e
        exact add_pos (mul_pos_of_neg_of_neg hneg (g.1 (by omega)))
          (mul_pos (by positivity) (h.2 (by omega)))

theorem at_cold (n : ℕ) : val 0 1 n = cold n := by
  unfold val cold
  have h := W_heat 0 n
  rw [mul_zero] at h
  rw [h]

theorem cold_flag (n : ℕ) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), flag (val 0 1 (n+1)) (val 0 1 n) x = if n%3 = 2 then 0 else 1 := by
  filter_upwards [cold_left n,cold_left (n+1)] with x h g
  rw [at_cold,at_cold]
  split
  · exact flag_zero (mul_pos (g.2 (by omega)) (h.2 (by omega)))
  · apply flag_one
    by_cases he : n%3 = 0
    · exact mul_neg_of_neg_of_pos (g.1 (by omega)) (h.2 (by omega))
    · exact mul_neg_of_pos_of_neg (g.2 (by omega)) (h.1 (by omega))

#print axioms cold_origin
#print axioms cold_pos
#print axioms cold_flag
end CubicAppell.Census
