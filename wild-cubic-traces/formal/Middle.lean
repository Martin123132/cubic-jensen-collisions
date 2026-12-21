import Symmetry

noncomputable section
namespace WildTrace.Digit

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B) (W : Digit p t j s)

omit [Fact p.Prime] in
include W in
lemma weight_mod (c : R) : M.x ∣ weight M.x c t + algebraMap R A c := by
  rw [weight, sub_right_comm, sub_add_cancel]
  exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by have := W.dim; omega)) _)

omit [Fact p.Prime] in
include W in
lemma generator_nil : IsNilpotent M.x :=
  M.x_nilpotent W.dvd (s := s) (by rw [← Nat.cast_pow, ZMod.natCast_self])

omit [Fact p.Prime] in
include W in
lemma weight_unit {c : R} (hc : IsUnit c) : IsUnit (weight M.x c t) := by
  apply near_unit ((hc.map (algebraMap R A)).neg)
  rw [sub_neg_eq_add]
  exact nil_of_factor (W.generator_nil M) (W.weight_mod M c)

include W in
lemma residue_dvd {r : R} (hr : W.residue r = 0) : M.x ∣ algebraMap R A r := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:R) = r := ⟨r.val, ZMod.natCast_zmod_val _⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hr
  rw [map_natCast]
  exact dvd_trans (M.x_dvd_p (by have := W.dim; omega)) (Nat.cast_dvd_cast hr)

include N in
lemma weight_ratio (ha : IsUnit a) (hb : IsUnit b) (c : ZMod p)
    (hc : W.residue a = W.residue b * c^3) :
    ∃ v : B, IsUnit v ∧ v^3 * weight N.x b t = weight N.x a t := by
  have h3 : IsUnit (3 : B) := by
    have h6 : IsUnit (6 : B) := by
      have hs := (six_unit (s := s) W.large).map (algebraMap R B)
      rw [show (6:R) = ((6:ℕ):R) by norm_num, map_natCast] at hs
      norm_num at hs
      exact hs
    rw [show (6:B) = 3*2 by norm_num] at h6
    exact (IsUnit.mul_iff.mp h6).1
  let r : R := c.val
  have hr : W.residue r = c := by
    dsimp [r]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hu : IsUnit r := by
    apply W.unit_of_residue
    intro h
    rw [← hr, h, zero_pow (by decide : 3 ≠ 0), mul_zero] at hc
    exact W.unit_residue a ha hc
  apply lift_cube h3 (W.weight_unit N hb) (hu.map (algebraMap R B))
  apply nil_of_factor (W.generator_nil N)
  have hd := W.residue_dvd N (r := a - b*r^3) (by rw [map_sub, map_mul, map_pow, hr, hc, sub_self])
  rw [map_sub, map_mul, map_pow] at hd
  have hh := dvd_add (dvd_sub
    (dvd_mul_of_dvd_right (W.weight_mod N b) ((algebraMap R B r)^3))
    (W.weight_mod N a)) hd
  convert hh using 1
  ring

omit [Fact p.Prime] in
include W in
lemma move_weight (c : R) : M.move N 1 (weight M.x c t) = weight N.x c t := by
  have hd := W.dim
  have h := M.move_pow N 1 (k := 1) (by omega)
  rw [pow_one, Units.val_one, one_smul, pow_one] at h
  unfold weight
  rw [map_sub, map_sub, h, M.move_scalar N 1 (by omega),
    ← Algebra.smul_def, map_smul, M.move_pow N 1 (by omega : E-1 < E),
    Units.val_one, one_smul, Algebra.smul_def]

include M N in
theorem cube_sufficient (ha : IsUnit a) (hb : IsUnit b) (hj : j ≤ t)
    (hc : ∃ c : ZMod p, W.residue a = W.residue b * c^3) :
    Equivalent R A B := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨v,hv,he⟩ := W.weight_ratio N ha hb c hc
  let F := M.move N 1
  let G := F.trans (unitMul R hv.unit)
  have hF (x : A) :
      tr R B (v^3 * F x) = tr R A x := by
    obtain ⟨z,rfl⟩ : weight M.x b t ∣ x := (W.weight_unit M hb).dvd
    have hd : red R B (v^3 * F (weight M.x b t*z)) =
        red R B (weight N.x a t * F z) := by
      rw [map_mul, W.product M N hj 1 (.inr rfl), W.move_weight M N,
        ← mul_assoc, ← map_mul, he, ← map_mul]
    exact (trace_congr _ hd).trans (W.symmetry M N hj z).symm
  refine ⟨G, fun x => ?_⟩
  change tr R B ((v * F x)^3) = tr R A (x^3)
  rw [mul_pow, ← hF (x^3)]
  apply trace_congr
  rw [map_mul, map_mul (red R B) _ (F (x^3)), W.cube_transfer M N hj 1 (.inr rfl)]

include M N in
/-- Exact classification in the middle interval, including its two endpoints. -/
theorem middle (ha : IsUnit a) (hb : IsUnit b) (hj : 0 < j) (hjt : j ≤ t) :
    Equivalent R A B ↔ ∃ c : ZMod p, W.residue a = W.residue b * c^3 := by
  refine ⟨?_, W.cube_sufficient M N ha hb hjt⟩
  rintro ⟨F,hF⟩
  exact W.cube_necessary M N hb hj F.toAddEquiv hF

end WildTrace.Digit
