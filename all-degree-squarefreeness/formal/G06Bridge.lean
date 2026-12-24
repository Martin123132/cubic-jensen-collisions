import Applications
import Arch13
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

structure Setup (p : ℕ) (x u : K) : Prop where
  prime : p.Prime
  big : 5 ≤ p
  small : ‖(p:K)‖ < 1
  hx : ‖x‖ < 1
  hu : ‖u‖ ≤ 1

namespace Setup
variable (c : Setup p x u)
include c
omit [IsUltrametricDist K] in
lemma pos : 0 < ‖(p:K)‖ := norm_pos_iff.mpr (by exact_mod_cast c.prime.ne_zero)

omit [CharZero K] in
lemma cop {i : ℕ} (nd : ¬ p ∣ i) : ‖(i:K)‖ = 1 := by
  have e := Nat.gcd_eq_gcd_ab p i
  rw [(c.prime.coprime_iff_not_dvd.mpr nd).gcd_eq_one] at e
  have eqK := congrArg (fun z : ℤ => (z : K)) e
  dsimp at eqK
  push_cast at eqK
  have small : ‖(p : K)‖ < 1 := c.small
  have hx := IsUltrametricDist.norm_intCast_le_one K (Nat.gcdA p i)
  have hy := IsUltrametricDist.norm_intCast_le_one K (Nat.gcdB p i)
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K _) ?_
  have h := IsUltrametricDist.norm_add_le_max ((p : K)*(Nat.gcdA p i : K))
    ((i : K)*(Nat.gcdB p i : K))
  rw [← eqK, norm_one, norm_mul, norm_mul] at h
  exact (le_max_iff.mp h).resolve_left
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt small).not_ge |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)

omit [CharZero K] in
lemma unit {i : ℕ} (hi : 0 < i) (l : i < p) : ‖(i:K)‖ = 1 :=
  c.cop (fun d => l.not_ge (Nat.le_of_dvd hi d))

omit [CharZero K] in
lemma shifted (j : ℕ) {i : ℕ} (hi : 0 < i) (l : i < p) :
    ‖((j*p+i:ℕ):K)‖ = 1 := by
  apply c.cop
  intro d
  exact l.not_ge (Nat.le_of_dvd hi ((Nat.dvd_add_right (dvd_mul_left p j)).mp d))
end Setup

abbrev Vec (K : Type*) := K × K × K

omit [CharZero K] [IsUltrametricDist K] in
lemma coords {v : Vec K} {r : ℝ} : ‖v‖ ≤ r ↔
    ‖v.1‖ ≤ r ∧ ‖v.2.1‖ ≤ r ∧ ‖v.2.2‖ ≤ r := by
  simp only [Prod.norm_def,max_le_iff]

omit [CharZero K] in
lemma vadd {v w : Vec K} {r : ℝ} (a : ‖v‖ ≤ r) (b : ‖w‖ ≤ r) :
    ‖v+w‖ ≤ r := by
  rcases coords.mp a with ⟨f,g,h⟩
  rcases coords.mp b with ⟨l,m,n⟩
  exact coords.mpr ⟨addBound f l,addBound g m,addBound h n⟩

def seed (z : K) : Vec K := (z,0,0)
def tail (v : Vec K) : Vec K := (0,v.2)
def lin (x u : K) (v : Vec K) := x*v.1 + u*v.2.1 + v.2.2

omit [CharZero K] [IsUltrametricDist K] in
lemma seedNorm (z : K) : ‖seed z‖ = ‖z‖ := by simp [seed,Prod.norm_def]

omit [CharZero K] [IsUltrametricDist K] in
lemma tailLe (v : Vec K) : ‖tail v‖ ≤ ‖v‖ := by
  simp only [tail,Prod.norm_def,norm_zero]
  exact max_le (norm_nonneg v) (le_max_right _ _)

omit [CharZero K] in
lemma linLe (c : Setup p x u) (v : Vec K) : ‖lin x u v‖ ≤ ‖v‖ := by
  obtain ⟨a,b,d⟩ := coords.mp (le_refl ‖v‖)
  exact addBound (addBound (leftBound c.hx.le a) (leftBound c.hu b)) d

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

def advance (x u : K) (d : K) : Vec K →ₗ[K] Vec K where
  toFun v := (lin x u v / d, v.1, v.2.1)
  map_add' := by
    intro a b
    ext <;> simp [lin]
    ring
  map_smul' := by
    intro a b
    ext <;> simp [lin]
    ring

def steps (x u : K) (s : ℕ) : ℕ → Vec K →ₗ[K] Vec K
  | 0 => LinearMap.id
  | i+1 => (advance x u ((s+(i+1):ℕ):K)).comp (steps x u s i)

/-- The multiple of p at the end of the block is left on the output. -/
def block (x u : K) (p j : ℕ) : Vec K →ₗ[K] Vec K :=
  (advance x u 1).comp (steps x u (j*p) (p-1))

def proj (K : Type*) [NormedField K] : Vec K →ₗ[K] Vec K where
  toFun := tail
  map_add' := by intro a b; simp [tail]
  map_smul' := by intro a b; simp [tail]

lemma advanceLe (c : Setup p x u) {d : K} (e : ‖d‖ = 1) (v : Vec K) :
    ‖advance x u d v‖ ≤ ‖v‖ := by
  obtain ⟨a,b,_⟩ := coords.mp (le_refl ‖v‖)
  refine coords.mpr ⟨?_,a,b⟩
  change ‖lin x u v / d‖ ≤ _
  rw [norm_div,e,div_one]; exact linLe c v

lemma stepsLe (c : Setup p x u) (j : ℕ) {i : ℕ} (l : i < p) (v : Vec K) :
    ‖steps x u (j*p) i v‖ ≤ ‖v‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (advanceLe c (c.shifted j (Nat.succ_pos i) l) _).trans (ih (by omega))

lemma blockLe (c : Setup p x u) (j : ℕ) (v : Vec K) :
    ‖block x u p j v‖ ≤ ‖v‖ :=
  (advanceLe c (norm_one) _).trans (stepsLe c j (by have := c.big; omega : p-1 < p) v)

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

lemma changeDivisor (c : Setup p x u) {d e : K} (a : ‖d‖ = 1) (b : ‖e‖ = 1)
    (q : ‖d-e‖ ≤ ‖(p:K)‖) (v : Vec K) :
    ‖advance x u d v - advance x u e v‖ ≤ ‖(p:K)‖ * ‖v‖ := by
  have z : 0 ≤ ‖(p:K)‖ * ‖v‖ := by positivity
  refine coords.mpr ⟨?_,by simpa [advance] using z,by simpa [advance] using z⟩
  change ‖lin x u v / d - lin x u v / e‖ ≤ _
  rw [div_sub_div _ _ (unitNe a) (unitNe b),mul_comm d (lin x u v),← mul_sub,norm_div,norm_mul d e,a,b,
    one_mul,div_one,norm_mul,norm_sub_rev,mul_comm]
  exact mul_le_mul q (linLe c v) (norm_nonneg _) (norm_nonneg _)

lemma stepsNear (c : Setup p x u) (j : ℕ) {i : ℕ} (l : i < p) (v : Vec K) :
    ‖steps x u (j*p) i v - steps x u (0*p) i v‖ ≤ ‖(p:K)‖ * ‖v‖ := by
  induction i with
  | zero => change ‖v-v‖ ≤ _; rw [sub_self,norm_zero]; positivity
  | succ i ih =>
    let w := steps x u (0*p) i v
    let d : K := ((j*p+(i+1):ℕ):K)
    let e : K := ((0*p+(i+1):ℕ):K)
    have a := c.shifted j (Nat.succ_pos i) l
    have b := c.shifted 0 (Nat.succ_pos i) l
    have diff : ‖d-e‖ ≤ ‖(p:K)‖ := by
      simp only [d,e,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,zero_mul,zero_add,add_sub_cancel_right]
      exact leftBound (IsUltrametricDist.norm_natCast_le_one K _) le_rfl
    let y := steps x u (j*p) i v
    change ‖advance x u d y - advance x u e w‖ ≤ _
    rw [← sub_add_sub_cancel _ (advance x u d w),← map_sub]
    exact vadd ((advanceLe c a _).trans (ih (by omega)))
      ((changeDivisor c a b diff w).trans (mul_le_mul_of_nonneg_left
        (stepsLe c 0 (by omega : i < p) v) (norm_nonneg _)))

theorem blockNear (c : Setup p x u) (j : ℕ) (v : Vec K) :
    ‖block x u p j v - block x u p 0 v‖ ≤ ‖(p:K)‖ * ‖v‖ := by
  unfold block
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub]
  exact (advanceLe c norm_one _).trans (stepsNear c j (by have := c.big; omega) v)

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

/-- j starts at zero. The scalar p(j+1) at the next boundary
is multiplied into the output, never inverted in the estimates. -/
structure Orbit (p : ℕ) (x u : K) (Y : ℕ → Vec K) : Prop where
  init : Y 0 = seed 1
  step : ∀ j, block x u p j (Y j) =
    ((p:K)*((j+1:ℕ):K)*(Y (j+1)).1,(Y (j+1)).2)

def T (p : ℕ) (x u : K) := block x u p 0
def v1 (p : ℕ) (x u : K) := proj K (T p x u (seed 1))
def v2 (p : ℕ) (x u : K) := proj K (T p x u (v1 p x u))
def lead (p : ℕ) (x u : K) := (T p x u (seed 1)).1
def second (p : ℕ) (x u : K) := (T p x u (v1 p x u)).1
def third (p : ℕ) (x u : K) := (T p x u (v2 p x u)).1

lemma v1Le (c : Setup p x u) : ‖v1 p x u‖ ≤ 1 :=
  (tailLe _).trans ((blockLe c 0 (seed 1)).trans (by rw [seedNorm,norm_one]))

lemma v2Le (c : Setup p x u) : ‖v2 p x u‖ ≤ 1 :=
  (tailLe _).trans ((blockLe c 0 _).trans (v1Le c))

lemma thirdLe (c : Setup p x u) : ‖third p x u‖ ≤ 1 :=
  (coords.mp ((blockLe c 0 _).trans (v2Le c))).1

omit [IsUltrametricDist K] in
lemma seedScale (z : K) : z • seed (1:K) = seed z := by simp [seed]

omit [IsUltrametricDist K] in
lemma initLead {Y : ℕ → Vec K} (o : Orbit p x u Y) :
    lead p x u = (p:K)*(Y 1).1 ∧ Y 1 = (Y 1).1 • seed (1:K) + v1 p x u := by
  have e := o.step 0
  rw [o.init] at e
  unfold lead v1 T
  rw [e,seedScale]
  constructor
  · simp
  · change Y 1 = seed _ + tail _
    ext <;> simp [tail,seed]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

def z (Y : ℕ → Vec K) (i : ℕ) := (Y i).1
def lag (g : ℕ → K) : ℕ → K
  | 0 => 0
  | i+1 => g i

structure Peak (Y : ℕ → Vec K) (k : ℕ) (R M : ℝ) (i : ℕ) : Prop where
  index : i ≤ k
  one : 1 ≤ M
  eq : R^i * ‖z Y i‖ = M
  le : ∀ j ≤ k, R^j * ‖z Y j‖ ≤ M
  lt : ∀ j ≤ k, i < j → R^j * ‖z Y j‖ < M

omit [IsUltrametricDist K] in
lemma peakExists (o : Orbit p x u Y) (k : ℕ) (R : ℝ) : ∃ M i, Peak Y k R M i := by
  classical
  let f (i : ℕ) := R^i * ‖z Y i‖
  let I := Finset.range (k+1)
  have a (i : ℕ) : i ∈ I ↔ i ≤ k := by simp [I]
  obtain ⟨m,hm,g⟩ := Finset.exists_max_image I f ⟨0,(a _).mpr (by omega)⟩
  let J := I.filter (fun j => f j = f m)
  have ne : J.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  let b := J.max' ne
  have d : b ∈ J := Finset.max'_mem _ _
  obtain ⟨l,e⟩ := Finset.mem_filter.mp d
  refine ⟨f m,b,(a _).mp l,?_,e,fun j h => g _ ((a _).mpr h),?_⟩
  · have v := g _ ((a 0).mpr (by omega))
    simpa [f,z,o.init,seed] using v
  · intro j hj u
    apply lt_of_le_of_ne (g _ ((a _).mpr hj))
    intro eq
    exact u.not_ge (Finset.le_max' J j (Finset.mem_filter.mpr ⟨(a _).mpr hj,eq⟩))

lemma fullSize (c : Setup p x u) (o : Orbit p x u Y)
    (r : 0 < R) (h : R < 1) (a : Peak Y k R M i) (l : j ≤ k) :
    R^j * ‖Y j‖ ≤ M := by
  induction j with
  | zero => simpa [o.init,seedNorm] using a.one
  | succ j ih =>
    have b := blockLe c j (Y j)
    rw [o.step j] at b
    have t : R^(j+1)*‖Y j‖ ≤ M := by
      rw [pow_succ',mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) h.le).trans (ih (by omega))
    rw [mul_comm,← le_div_iff₀ (by positivity),coords]
    rw [mul_comm,← le_div_iff₀ (pow_pos r _)] at t
    have v := coords.mp (b.trans t)
    exact ⟨(le_div_iff₀ (pow_pos r _)).mpr (by rw [mul_comm]; exact a.le _ l),v.2⟩

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

omit [IsUltrametricDist K] in
lemma projStep (o : Orbit p x u Y) (j : ℕ) :
    Y (j+1) = z Y (j+1) • seed (1:K) + proj K (block x u p j (Y j)) := by
  rw [o.step,seedScale]
  change _ = seed _ + tail _
  ext <;> simp [seed,tail,z]

lemma propagate (c : Setup p x u) (r : 0 < R) (j : ℕ)
    {v w : Vec K} (b : R^j * ‖v‖ ≤ M) (a : R^j * ‖v-w‖ ≤ S)
    (d : ‖(p:K)‖*M ≤ S) :
    R^j * ‖block x u p j v - T p x u w‖ ≤ S := by
  rw [mul_comm,← le_div_iff₀ (pow_pos r _),← sub_add_sub_cancel _ (T p x u v)]
  apply vadd
  · apply (blockNear c j v).trans
    rw [le_div_iff₀ (pow_pos r _),mul_assoc,mul_comm ‖v‖]
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans d
  · rw [← map_sub]
    exact (blockLe c 0 _).trans ((le_div_iff₀ (pow_pos r _)).mpr (by rwa [mul_comm]))

omit [IsUltrametricDist K] in
lemma projectSize (o : Orbit p x u Y) (r : 0 < R) {w : Vec K}
    (a : R^j * ‖block x u p j (Y j) - T p x u w‖ ≤ S) :
    R^(j+1) * ‖Y (j+1) - (z Y (j+1) • seed (1:K) + proj K (T p x u w))‖ ≤ R*S := by
  rw [projStep o j,add_sub_add_left_eq_sub,← map_sub,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (tailLe _) (pow_pos r _).le).trans a) r.le

def start (Y : ℕ → Vec K) (j : ℕ) := z Y j • seed (1:K)
def firstTwo (p : ℕ) (x u : K) (Y : ℕ → Vec K) (j : ℕ) :=
  start Y j + lag (z Y) j • v1 p x u
def allThree (p : ℕ) (x u : K) (Y : ℕ → Vec K) (j : ℕ) :=
  firstTwo p x u Y j + lag (lag (z Y)) j • v2 p x u

lemma firstError (c : Setup p x u) (o : Orbit p x u Y)
    (r : 0 < R) (h : R < 1) (a : Peak Y k R M i) (l : j ≤ k) :
    R^j * ‖Y j - start Y j‖ ≤ R*M := by
  have m : 0 < M := zero_lt_one.trans_le a.one
  cases j with
  | zero => simp [start,z,o.init,seed]; positivity
  | succ j =>
    unfold start
    rw [projStep o j,add_sub_cancel_left,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ((tailLe _).trans (blockLe c j _)) (pow_pos r _).le).trans
        (fullSize c o r h a (by omega : j ≤ k))) r.le

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

structure Scale (p : ℕ) (x : K) (R : ℝ) : Prop where
  pos : 0 < R
  lt : R < 1
  lo : ‖(p:K)‖ ≤ R
  hi : R^3 ≤ ‖(p:K)‖

lemma twoError (c : Setup p x u) (o : Orbit p x u Y)
    (s : Scale p x R) (a : Peak Y k R M i) (l : j ≤ k) :
    R^j * ‖Y j - firstTwo p x u Y j‖ ≤ R^2*M := by
  have m : 0 < M := zero_lt_one.trans_le a.one
  cases j with
  | zero => simp [firstTwo,start,z,o.init,seed,lag]; positivity
  | succ j =>
    have b := fullSize c o s.pos s.lt a (by omega : j ≤ k)
    have t := propagate c s.pos j b (firstError c o s.pos s.lt a (by omega))
      (mul_le_mul_of_nonneg_right s.lo m.le)
    have f := projectSize o s.pos t
    rw [start,map_smul,map_smul,← mul_assoc,← sq] at f
    exact f

lemma threeError (c : Setup p x u) (o : Orbit p x u Y)
    (s : Scale p x R) (a : Peak Y k R M i) (l : j ≤ k) :
    R^j * ‖Y j - allThree p x u Y j‖ ≤ ‖(p:K)‖ * M := by
  have m : 0 < M := zero_lt_one.trans_le a.one
  cases j with
  | zero => simp [allThree,firstTwo,start,z,o.init,seed,lag]; positivity
  | succ j =>
    have b := fullSize c o s.pos s.lt a (by omega : j ≤ k)
    have l1 := twoError c o s a (by omega : j ≤ k)
    have t := propagate c s.pos j b (l1.trans (le_max_left _ (‖(p:K)‖*M))) (le_max_right _ _)
    have f := projectSize o s.pos t
    have e : R * max (R^2*M) (‖(p:K)‖*M) ≤ ‖(p:K)‖ * M := by
      rcases le_total (R^2*M) (‖(p:K)‖*M) with h|h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_left (by positivity) s.lt.le
      · rw [max_eq_left h,← mul_assoc,← pow_succ']
        exact mul_le_mul_of_nonneg_right s.hi m.le
    rw [firstTwo,start,map_add,map_smul,map_smul,map_add,map_smul,map_smul,← add_assoc] at f
    exact f.trans e

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

def response (p : ℕ) (x u : K) (Y : ℕ → Vec K) (j : ℕ) :=
  z Y j * lead p x u + lag (z Y) j * second p x u + lag (lag (z Y)) j * third p x u

omit [IsUltrametricDist K] in
lemma readTop (j : ℕ) :
    (T p x u (allThree p x u Y j)).1 = response p x u Y j := by
  unfold allThree firstTwo start
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rfl

omit [IsUltrametricDist K] in
lemma scaled (r : 0 < R) {x : K} : R * ‖x‖ < S ↔ ‖x‖ < S / R := by
  rw [lt_div_iff₀ r,mul_comm]

/-- Past the last maximum the new first coordinate cannot be large.
The comparison error loses another factor R on the output. -/
lemma outputLt (c : Setup p x u) (o : Orbit p x u Y)
    (s : Scale p x R) (a : Peak Y k R M i) (l : j+1 ≤ k) (b : i ≤ j) :
    R^(j+1) * ‖response p x u Y j‖ < ‖(p:K)‖ * M := by
  have m : 0 < M := zero_lt_one.trans_le a.one
  have pp : 0 < ‖(p:K)‖ := by
    have : 0 < R := s.pos
    exact lt_of_lt_of_le (by positivity) s.hi
  have q := fullSize c o s.pos s.lt a (by omega : j ≤ k)
  have u1 := propagate c s.pos j q (threeError c o s a (by omega)) le_rfl
  have g := (coords.mp ((le_div_iff₀ (pow_pos s.pos _)).mpr
    (show ‖block x u p j (Y j)-T p x u (allThree p x u Y j)‖*R^j ≤ ‖(p:K)‖*M
      by rw [mul_comm]; exact u1))).1
  rw [Prod.fst_sub,readTop,o.step] at g
  let v := (p:K)*((j+1:ℕ):K)*z Y (j+1)
  have h : R^(j+1)*‖v - response p x u Y j‖ < ‖(p:K)‖*M := by
    rw [pow_succ',mul_assoc]
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left (mul_pos pp m) s.lt)
    refine mul_le_mul_of_nonneg_left ?_ s.pos.le
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos s.pos j)).mp g
  have t : R^(j+1)*‖v‖ < ‖(p:K)‖*M := by
    unfold v
    rw [norm_mul,norm_mul]
    have w := mul_le_of_le_one_right (norm_nonneg (p:K))
      (IsUltrametricDist.norm_natCast_le_one K (j+1))
    calc
      _ = (‖(p:K)‖ * ‖((j+1:ℕ):K)‖)*(R^(j+1)*‖z Y (j+1)‖) := by ring
      _ ≤ ‖(p:K)‖*(R^(j+1)*‖z Y (j+1)‖) :=
        mul_le_mul_of_nonneg_right w (by have := s.pos; positivity)
      _ < _ := mul_lt_mul_of_pos_left (a.lt _ l (by omega)) pp
  rw [scaled (pow_pos s.pos (j+1))] at t h ⊢
  have e := (subBound (le_max_left ‖v‖ ‖v-response p x u Y j‖)
    (le_max_right _ _)).trans_lt (max_lt t h)
  rwa [sub_sub_cancel] at e

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

variable {d : ℕ} {a b f : K} {P : ℝ}

omit [IsUltrametricDist K] in
lemma score (R : ℝ) (d j : ℕ) (v w : K) :
    R^(j+d) * ‖v*w‖ = R^d*‖w‖ * (R^j*‖v‖) := by
  rw [pow_add,norm_mul]; ring

omit [IsUltrametricDist K] in
lemma atPeak (q : Peak Y k R M i) (e : R^d*‖a‖ = P) :
    R^(i+d) * ‖z Y i*a‖ = P*M := by rw [score,q.eq,e]

omit [IsUltrametricDist K] in
lemma offPeak (q : Peak Y k R M i) (r : 0 < R) (pp : 0 < P)
    (e : R^d*‖a‖ ≤ P) (h : j ≤ k) (l : i < j) :
    R^(j+d) * ‖z Y j*a‖ < P*M := by
  rw [score]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity))
    (mul_lt_mul_of_pos_left (q.lt _ h l) pp)

omit [IsUltrametricDist K] in
lemma offScale (q : Peak Y k R M i) (r : 0 < R) (e : R^d*‖a‖ < P) (h : j ≤ k) :
    R^(j+d) * ‖z Y j*a‖ < P*M := by
  rw [score]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (q.le _ h) (by positivity))
    (mul_lt_mul_of_pos_right e (zero_lt_one.trans_le q.one))

lemma strictPair (r : 0 < R) (e : R*‖a‖ < S) (g : R*‖b‖ < S) :
    R*‖a+b‖ < S :=
  (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) r.le).trans_lt
    (by rw [mul_max_of_nonneg _ _ r.le]; exact max_lt e g)

lemma impossible (r : 0 < R) (e : R*‖a‖ = S) (l : R*‖b‖ < S) (g : R*‖a+b‖ < S) :
    False := by
  rw [← e] at l
  have t := lt_of_mul_lt_mul_left l r.le
  rw [closeNorm (y:=a) (by rw [add_sub_cancel_left]; exact t),e] at g
  exact g.false

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

variable (c : Setup p x u) (o : Orbit p x u Y)
variable (s : Scale p x R) (q : Peak Y k R M i)

omit [IsUltrametricDist K] in
lemma Scale.positive (s : Scale p x R) : 0 < ‖(p:K)‖ :=
  (pow_pos s.pos 3).trans_le s.hi

include c o s q

theorem oneLast (a : R^1*‖lead p x u‖ = ‖(p:K)‖)
    (b : R^2*‖second p x u‖ < ‖(p:K)‖) (f : R^3*‖third p x u‖ < ‖(p:K)‖) :
    i = k := by
  by_contra e
  have ik := q.index
  have h := outputLt c o s q (by omega : i+1 ≤ k) le_rfl
  have r := s.pos
  have m := mul_pos s.positive (zero_lt_one.trans_le q.one)
  have l : R^(i+1)*‖lag (z Y) i * second p x u‖ < ‖(p:K)‖*M := by
    cases i with
    | zero => simpa [lag] using m
    | succ j => exact offScale q r b (by omega : j ≤ k)
  have d : R^(i+1)*‖lag (lag (z Y)) i * third p x u‖ < ‖(p:K)‖*M := by
    match i with
    | 0 => simpa [lag] using m
    | 1 => simpa [lag] using m
    | j+2 => exact offScale q r f (by omega : j ≤ k)
  rw [response,add_assoc] at h
  exact impossible (pow_pos r _) (atPeak q a) (strictPair (pow_pos r _) l d) h

theorem twoLast (a : R^1*‖lead p x u‖ ≤ ‖(p:K)‖)
    (b : R^2*‖second p x u‖ = ‖(p:K)‖) (f : R^3*‖third p x u‖ < ‖(p:K)‖) :
    k ≤ i+1 := by
  by_contra e
  have h := outputLt c o s q (by omega : i+1+1 ≤ k) (by omega)
  have r := s.pos
  have l := offPeak q r s.positive a (by omega : i+1 ≤ k) (by omega)
  have d : R^(i+2)*‖lag (z Y) i * third p x u‖ < ‖(p:K)‖*M := by
    cases i with
    | zero => simpa [lag] using mul_pos s.positive (zero_lt_one.trans_le q.one)
    | succ j => exact offScale q r f (by omega : j ≤ k)
  rw [response,add_comm (z Y _ * _),add_assoc (lag _ _ * _)] at h
  exact impossible (pow_pos r _) (atPeak q b) (strictPair (pow_pos r _) l d) h

theorem threeLast (a : R^1*‖lead p x u‖ ≤ ‖(p:K)‖)
    (b : R^2*‖second p x u‖ ≤ ‖(p:K)‖) (f : R^3*‖third p x u‖ = ‖(p:K)‖) :
    k ≤ i+2 := by
  by_contra e
  have h := outputLt c o s q (by omega : i+2+1 ≤ k) (by omega)
  have r := s.pos
  have l := offPeak q r s.positive a (by omega : i+2 ≤ k) (by omega)
  have d := offPeak q r s.positive b (by omega : i+1 ≤ k) (by omega)
  rw [response,add_comm (_:K)] at h
  exact impossible (pow_pos r _) (atPeak q f) (strictPair (pow_pos r _) l d) h

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

def strip (K : Type*) [NormedField K] (p : ℕ) : ℕ → K
  | 0 => 1
  | i+1 => ((p+(i+1):ℕ):K)*strip K p i

omit [IsUltrametricDist K] in
lemma stripFac (p i : ℕ) : fac K (p+i) = strip K p i * fac K p := by
  induction i with
  | zero => simp [strip]
  | succ i h =>
    rw [← Nat.add_assoc,facStep,h,strip,mul_assoc]
    push_cast
    ring

lemma unitFac (c : Setup p x u) {i : ℕ} (l : i < p) : ‖fac K i‖ = 1 := by
  induction i with
  | zero => simp [fac]
  | succ i ih =>
    rw [facStep,norm_mul,ih (by omega),mul_one,← Nat.cast_succ]
    exact c.unit (by omega) l

lemma stripNear (c : Setup p x u) {i : ℕ} (l : i < p) :
    ‖strip K p i - fac K i‖ ≤ ‖(p:K)‖ := by
  induction i with
  | zero => simp [strip,fac]
  | succ i ih =>
    have a := leftBound (IsUltrametricDist.norm_natCast_le_one K (p+(i+1))) (ih (by omega))
    have b : ‖(p:K)*fac K i‖ ≤ ‖(p:K)‖ := by rw [norm_mul,unitFac c (by omega),mul_one]
    rw [strip,facStep]
    convert addBound a b using 2
    push_cast
    ring

lemma stripNorm (c : Setup p x u) {i : ℕ} (l : i < p) :
    ‖strip K p i‖ = 1 := closeUnit (unitFac c l) c.small (stripNear c l)

omit [IsUltrametricDist K] in
lemma facP (c : Setup p x u) : fac K p = (p:K)*fac K (p-1) := by
  have e := facStep (K:=K) (p-1)
  rwa [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel c.prime.pos] at e

lemma facPnorm (c : Setup p x u) : ‖fac K p‖ = ‖(p:K)‖ := by
  rw [facP c,norm_mul,unitFac c (by have := c.big; omega),mul_one]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

lemma twoUnit (c : Setup p x u) : ‖(2:K)‖ = 1 := by
  have := c.big
  simpa using c.unit (by decide : 0 < 2) (by omega)

lemma threeUnit (c : Setup p x u) : ‖(3:K)‖ = 1 := by
  have := c.big
  simpa using c.unit (by decide : 0 < 3) (by omega)

lemma termSize (c : Setup p x u) {a b d : ℕ} (hb : b < p) (hd : d < p) :
    ‖term x u (a,b,d)‖ = ‖x‖^a * ‖u‖^b / ‖fac K a‖ := by
  simp only [term,mon,bot,norm_div,norm_mul,norm_pow,unitFac c hb,
    unitFac c hd,twoUnit c,threeUnit c,one_pow,mul_one]

lemma sumMax {s : Finset Ix} {f : Ix → K} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addBound (h _ (Finset.mem_insert_self _ _))
      (ih fun j e => h _ (Finset.mem_insert_of_mem e))

lemma atP (c : Setup p x u) : ‖H x u p - x^p / fac K p‖ ≤ 1 := by
  have e : (p,0,0) ∈ atoms p 0 := by simp [memAtoms,wt]
  have f : term x u (p,0,0) = x^p / fac K p := by simp [term,mon,bot,fac]
  rw [H,← f,← Finset.sum_erase_eq_sub e]
  apply sumMax zero_le_one
  rintro ⟨a,b,d⟩ h
  simp only [Finset.mem_erase,memAtoms,wt,ne_eq,Prod.mk.injEq] at h
  have l := c.big
  rw [termSize c (by omega) (by omega),unitFac c (by omega),div_one]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) c.hx.le) (by positivity)
    (pow_le_one₀ (norm_nonneg _) c.hu)

def cap (p : ℕ) (x : K) := max ‖(p:K)‖ (‖x‖^p)

variable [CharZero K]
lemma otherTerm (c : Setup p x u) {a b d : ℕ} (h : a+2*b+3*d=2*p)
    (l : a < 2*p) (e : b < p) : ‖(2:K)*p*term x u (a,b,d)‖ ≤ cap p x := by
  rw [norm_mul,norm_mul,twoUnit c,one_mul,termSize c e (by omega)]
  have g : ‖x‖^a*‖u‖^b ≤ ‖x‖^a :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) c.hu)
  unfold cap
  by_cases small : a < p
  · rw [unitFac c small,div_one]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (g.trans (pow_le_one₀ (norm_nonneg _) c.hx.le))).trans (le_max_left _ _)
  have j : ‖fac K a‖ = ‖(p:K)‖ := by
    conv => lhs; rw [show a=p+(a-p) by omega,stripFac,norm_mul,stripNorm c (by omega),
      one_mul,facPnorm c]
  rw [j,mul_div_cancel₀ _ (c.pos.ne')]
  exact (g.trans (pow_le_pow_of_le_one (norm_nonneg _) c.hx.le (by omega))).trans (le_max_right _ _)

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

def padded (x u : K) : ℕ → K
  | 0 => 0
  | 1 => 0
  | i+2 => H x u i

def triple (x u : K) (i : ℕ) : Vec K := (H x u i,padded x u (i+1),padded x u i)
def state (p : ℕ) (x u : K) (j : ℕ) := triple x u (j*p)

omit [IsUltrametricDist K] in
lemma jetStep (x u : K) (i : ℕ) : ((i+1:ℕ):K)*H x u (i+1) = lin x u (triple x u i) := by
  match i with
  | 0 => simp [lin,triple,hOne,hZero,padded]
  | 1 => simpa [lin,triple,padded,hZero,hOne] using hTwo x u
  | i+2 =>
    change ((i+3:ℕ):K)*H x u (i+3) = x*H x u (i+2)+u*H x u (i+1)+H x u i
    push_cast
    exact hstep x u i

omit [IsUltrametricDist K] in
lemma jetIter (x u : K) (s i : ℕ) : steps x u s i (triple x u s) = triple x u (s+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [steps,LinearMap.comp_apply,ih]
    have h : ((s+i+1:ℕ):K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s+i)
    change (lin x u (triple x u (s+i)) / ((s+i+1:ℕ):K),_,_) = _
    rw [← jetStep,mul_comm, mul_div_cancel_right₀ _ h]
    rfl

omit [IsUltrametricDist K] in
theorem actualOrbit (hp : 0 < p) (x u : K) : Orbit p x u (state p x u) := by
  constructor
  · simp [state,triple,seed,padded,hZero]
  intro j
  unfold state block
  rw [LinearMap.comp_apply,jetIter]
  have e : (j+1)*p = j*p+(p-1)+1 := by rw [Nat.succ_mul]; omega
  change (lin x u (triple x u (j*p+(p-1))) / 1,_,_) = _
  rw [div_one,← jetStep,← e]
  have a : (((j+1)*p:ℕ):K) = (p:K)*((j+1:ℕ):K) := by rw [Nat.cast_mul,mul_comm]
  rw [a]
  conv => rhs; arg 2; rw [e]
  rfl

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

def pureX (p : ℕ) (x : K) := x^p/fac K p
def pureU (p : ℕ) (u : K) := (2:K)*p*(u^p / (2^p*fac K p))
def pureXX (p : ℕ) (x : K) := (2:K)*p*(x^(2*p)/fac K (2*p))

lemma atDouble (c : Setup p x u) :
    ‖2*(p:K)*H x u (2*p) - pureXX p x - pureU p u‖ ≤ cap p x := by
  let f (z : Ix) := 2*(p:K)*term x u z
  have a : (2*p,0,0) ∈ atoms (2*p) 0 := by simp [memAtoms,wt]
  have b : (0,p,0) ∈ (atoms (2*p) 0).erase (2*p,0,0) := by
    simp [memAtoms,wt,c.prime.pos.ne']
  have fa : f (2*p,0,0) = pureXX p x := by simp [f,term,mon,bot,pureXX,fac]
  have fb : f (0,p,0) = pureU p u := by simp [f,term,mon,bot,pureU,fac]
  rw [H,Finset.mul_sum,← fa,← fb]
  change ‖(∑ z ∈ atoms (2*p) 0, f z) - f _ - f _‖ ≤ _
  rw [← Finset.sum_erase_eq_sub a,← Finset.sum_erase_eq_sub b]
  apply sumMax (le_max_of_le_left (norm_nonneg _))
  rintro ⟨a,b,d⟩ h
  simp only [Finset.mem_erase,memAtoms,wt,ne_eq,Prod.mk.injEq] at h
  exact otherTerm c (by omega) (by omega) (by omega)

lemma uNorm (c : Setup p x u) : ‖pureU p u‖ = ‖u‖^p := by
  unfold pureU
  rw [norm_mul,norm_mul,norm_div,norm_mul,norm_pow,norm_pow,twoUnit c,one_pow,one_mul,
    one_mul,facPnorm c,mul_div_cancel₀ _ c.pos.ne']

omit [IsUltrametricDist K] in
lemma leadCalc (c : Setup p x u) :
    lead p x u = (p:K)*H x u p := by
  simpa only [state,one_mul,triple] using (initLead (actualOrbit c.prime.pos x u)).1

lemma leadApprox (c : Setup p x u) :
    ‖lead p x u - x^p/fac K (p-1)‖ ≤ ‖(p:K)‖ := by
  have a : (p:K) ≠ 0 := norm_pos_iff.mp c.pos
  have e := atP c
  rw [facP c,← div_div,div_right_comm] at e
  rw [leadCalc c,show (p:K)*H x u p - x^p / fac K (p-1) =
      (p:K)*(H x u p - x^p / fac K (p-1) / p) by field_simp,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) e

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

lemma capLead (c : Setup p x u) : ‖lead p x u‖ ≤ cap p x := by
  have h : ‖x^p / fac K (p-1)‖ = ‖x‖^p := by
    rw [norm_div,norm_pow,unitFac c (by have := c.big; omega),div_one]
  rw [← sub_add_cancel (lead p x u) (x^p / fac K (p-1))]
  exact addBound ((leadApprox c).trans (le_max_left _ _)) (h.trans_le (le_max_right _ _))

lemma leadSharp (c : Setup p x u) (s : ‖(p:K)‖ < ‖x‖^p) :
    ‖lead p x u‖ = ‖x‖^p := by
  have h : ‖x^p / fac K (p-1)‖ = ‖x‖^p := by
    rw [norm_div,norm_pow,unitFac c (by have := c.big; omega),div_one]
  exact (closeNorm ((leadApprox c).trans_lt (s.trans_eq h.symm))).trans h

lemma leadStrip (c : Setup p x u) :
    ‖lead p x u - x^p/strip K p (p-1)‖ ≤ ‖(p:K)‖ := by
  have l : p-1<p := by have := c.big; omega
  have a := unitFac c l
  have b := stripNorm c l
  apply closeChain (leadApprox c)
  rw [div_sub_div _ _ (unitNe a) (unitNe b),mul_comm (fac K (p-1)) (x^p),
    ← mul_sub,norm_div,norm_mul (fac K _),a,b,mul_one,div_one]
  exact leftBound (powBound c.hx.le _) (stripNear c l)

lemma xx (c : Setup p x u) :
    pureXX p x = x^p / strip K p (p-1) * pureX p x := by
  have h := c.big
  have a : fac K (2*p) = (2:K)*p * (strip K p (p-1) * fac K p) := by
    rw [← stripFac,show 2*p=p+(p-1)+1 by omega,facStep]
    congr 1
    rw [← Nat.cast_succ,show (p+(p-1)).succ=2*p by omega]
    push_cast
    rfl
  have j := facNe (K:=K) p
  have k := unitNe (stripNorm c (by omega : p-1<p))
  have r := norm_pos_iff.mp c.pos
  unfold pureXX pureX
  rw [a,mul_comm 2 p,pow_mul]
  field_simp

lemma removeXX (c : Setup p x u) :
    ‖lead p x u * H x u p - pureXX p x‖ ≤ cap p x := by
  let a := x^p / strip K p (p-1)
  have l := c.big
  have b : ‖a‖ ≤ cap p x := by
    unfold a cap
    rw [norm_div,norm_pow,stripNorm c (by omega),div_one]
    exact le_max_right _ _
  have d : ‖(p:K)‖ * ‖H x u p‖ ≤ cap p x := by
    rw [← norm_mul,← leadCalc c]
    exact capLead c
  have e : ‖(lead p x u-a) * H x u p‖ ≤ cap p x := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (leadStrip c) (norm_nonneg _)).trans d
  have f : ‖a * (H x u p - pureX p x)‖ ≤ cap p x := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (atP c)).trans b
  rw [xx c]
  change ‖_ - a * _‖ ≤ _
  convert addBound e f using 2
  ring

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot

omit [CharZero K] in
lemma firstSize {Y : ℕ → Vec K} (c : Setup p x u) (o : Orbit p x u Y)
    (l : ‖lead p x u‖ ≤ cap p x) :
    ‖(p:K)‖ * ‖Y 1‖ ≤ cap p x := by
  rw [← norm_smul,(initLead o).2,smul_add]
  apply vadd
  · rw [norm_smul,norm_smul,seedNorm,norm_one,mul_one,← norm_mul,← (initLead o).1]
    exact l
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v1Le c)).trans (le_max_left _ _)

omit [CharZero K] in
lemma firstTest {Y : ℕ → Vec K} (c : Setup p x u) (o : Orbit p x u Y)
    (l : ‖lead p x u‖ ≤ cap p x) :
    ‖2*(p:K)*(Y 2).1 - (lead p x u * (Y 1).1 + second p x u)‖ ≤ cap p x := by
  have w : (block x u p 1 (Y 1)).1 = 2*(p:K)*(Y 2).1 := by
    rw [o.step]
    change (p:K)*((1+1:ℕ):K)*(Y 2).1 = _
    push_cast
    ring
  have h : (block x u p 0 (Y 1)).1 = lead p x u * (Y 1).1 + second p x u := by
    conv => lhs; rw [(initLead o).2,map_add,map_smul]
    change (Y 1).1 * lead p x u + second p x u = _
    rw [mul_comm]
  rw [← w,← h]
  exact (coords.mp ((blockNear c 1 (Y 1)).trans (firstSize c o l))).1

theorem secondApprox (c : Setup p x u) : ‖second p x u - pureU p u‖ ≤ cap p x := by
  have e := firstTest c (actualOrbit c.prime.pos x u) (capLead c)
  change ‖2*(p:K)*H x u (2*p) - (lead p x u * H x u (1*p) + second p x u)‖ ≤ _ at e
  rw [one_mul] at e
  convert subBound (subBound (atDouble c) e) (removeXX c) using 2
  ring

theorem secondSize (c : Setup p x u) :
    ‖second p x u‖ ≤ max (cap p x) (‖u‖^p) := by
  rw [← sub_add_cancel (second p x u) (pureU p u)]
  exact addBound ((secondApprox c).trans (le_max_left _ _)) ((uNorm c).trans_le (le_max_right _ _))

theorem secondSharp (c : Setup p x u) (l : cap p x < ‖u‖^p) :
    ‖second p x u‖ = ‖u‖^p :=
  (closeNorm ((secondApprox c).trans_lt (l.trans_eq (uNorm c).symm))).trans (uNorm c)

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

def shape (v : Vec K) (i : ℕ) : Prop :=
  (i%3 = 0 ∧ ‖v.1‖ = 1 ∧ ‖v.2.1‖ < 1 ∧ ‖v.2.2‖ < 1) ∨
  (i%3 = 1 ∧ ‖v.1‖ < 1 ∧ ‖v.2.1‖ = 1 ∧ ‖v.2.2‖ < 1) ∨
  (i%3 = 2 ∧ ‖v.1‖ < 1 ∧ ‖v.2.1‖ < 1 ∧ ‖v.2.2‖ = 1)

lemma rotation (c : Setup p x u) (small : ‖u‖ < 1) {v : Vec K} {i : ℕ}
    (e : shape v i) {d : K} (h : ‖d‖ = 1) :
    shape (advance x u d v) (i+1) := by
  have a : ‖v.1‖ ≤ 1 ∧ ‖v.2.1‖ ≤ 1 := by
    rcases e with ⟨_,f,g,_⟩|⟨_,f,g,_⟩|⟨_,f,g,_⟩ <;> constructor <;> linarith
  have l : ‖x*v.1+u*v.2.1‖ < 1 := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul]
    exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) a.1).trans_lt c.hx)
      ((mul_le_of_le_one_right (norm_nonneg _) a.2).trans_lt small)
  have g : ‖(advance x u d v).1‖ = ‖x*v.1+u*v.2.1+v.2.2‖ := by
    change ‖lin x u v / d‖ = _
    rw [norm_div,h,div_one]; rfl
  rcases e with ⟨b,t,m,n⟩|⟨b,t,m,n⟩|⟨b,t,m,n⟩
  · refine .inr (.inl ⟨by omega,?_,t,m⟩)
    rw [g]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt l n)
  · refine .inr (.inr ⟨by omega,?_,t,m⟩)
    rw [g]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt l n)
  · refine .inl ⟨by omega,?_,t,m⟩
    rw [g]
    exact (closeNorm (y:=v.2.2) (by rw [add_sub_cancel_right,n]; exact l)).trans n

lemma cycles (c : Setup p x u) (s : ‖u‖ < 1) {v : Vec K} {i : ℕ}
    (e : shape v i) : shape (T p x u v) (i+p) := by
  have aux (j : ℕ) (l : j < p) :
      shape (steps x u (0*p) j v) (i+j) := by
    induction j with
    | zero => exact e
    | succ j ih => exact rotation c s (ih (by omega)) (c.shifted 0 (by omega) l)
  have h := c.big
  have a := rotation c s (aux (p-1) (by omega)) norm_one
  rw [show i+(p-1)+1=i+p by omega] at a
  exact a

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}

omit [IsUltrametricDist K] in
lemma trim {v : Vec K} {i : ℕ} (e : shape v i) (h : i%3 ≠ 0) :
    shape (proj K v) i := by
  rcases e with ⟨b,_,_,_⟩|⟨b,_,d,f⟩|⟨b,_,d,f⟩
  · exact (h b).elim
  · exact .inr (.inl ⟨b,show ‖(0:K)‖ < 1 by simp,d,f⟩)
  · exact .inr (.inr ⟨b,show ‖(0:K)‖ < 1 by simp,d,f⟩)

lemma thirdNorm (c : Setup p x u) (s : ‖u‖ < 1) : ‖third p x u‖ = 1 := by
  have l := c.big
  have r : ¬ 3 ∣ p := fun h => by
    have := (Nat.dvd_prime c.prime).mp h
    omega
  have e : shape (seed (1:K)) 0 := .inl (by simp [seed])
  have g : shape (v1 p x u) (0+p) := trim (cycles c s e) (by omega)
  have h : shape (v2 p x u) (0+p+p) := trim (cycles c s g) (by omega)
  rcases cycles c s h with ⟨_,a,_⟩|⟨a,_⟩|⟨a,_⟩
  · exact a
  · omega
  · omega

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

structure Balance (p : ℕ) (x u : K) (R : ℝ) : Prop extends Scale p x R where
  first : R * ‖x‖^p ≤ ‖(p:K)‖
  pair : R^2 * ‖u‖^p ≤ ‖(p:K)‖
  active : R^3 = ‖(p:K)‖ ∨ R^2 * ‖u‖^p = ‖(p:K)‖ ∨ R * ‖x‖^p = ‖(p:K)‖

namespace Balance
variable (d : Balance p x u R)
include d
omit [CharZero K] [IsUltrametricDist K] in
lemma capBound : R * cap p x ≤ ‖(p:K)‖ := by
  rw [cap,mul_max_of_nonneg _ _ d.pos.le]
  exact max_le (mul_le_of_le_one_left (norm_nonneg _) d.lt.le) d.first

omit [CharZero K] [IsUltrametricDist K] in
lemma capStrict : R^2 * cap p x < ‖(p:K)‖ := by
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left d.capBound d.pos.le).trans_lt
    (mul_lt_of_lt_one_left d.toScale.positive d.lt)

variable (c : Setup p x u)
include c
lemma firstLe : R^1 * ‖lead p x u‖ ≤ ‖(p:K)‖ := by
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_left (capLead c) d.pos.le).trans d.capBound

lemma secondLe : R^2 * ‖second p x u‖ ≤ ‖(p:K)‖ := by
  refine (mul_le_mul_of_nonneg_left (secondSize c) (sq_nonneg R)).trans ?_
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  exact max_le d.capStrict.le d.pair

lemma secondEq (h : R^2 * ‖u‖^p = ‖(p:K)‖) :
    R^2 * ‖second p x u‖ = ‖(p:K)‖ := by
  have l := d.capStrict
  rw [← h] at l
  rw [secondSharp c (lt_of_mul_lt_mul_left l (sq_nonneg R)),h]

lemma secondLt (h : R^2 * ‖u‖^p < ‖(p:K)‖) :
    R^2 * ‖second p x u‖ < ‖(p:K)‖ := by
  refine (mul_le_mul_of_nonneg_left (secondSize c) (sq_nonneg R)).trans_lt ?_
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  exact max_lt d.capStrict h

lemma firstEq (h : R * ‖x‖^p = ‖(p:K)‖) :
    R^1 * ‖lead p x u‖ = ‖(p:K)‖ := by
  have l := mul_lt_of_lt_one_left d.toScale.positive d.lt
  have f : R * ‖(p:K)‖ < R * ‖x‖^p := l.trans_eq h.symm
  rw [pow_one,leadSharp c (lt_of_mul_lt_mul_left f d.pos.le),h]

omit c [CharZero K] [IsUltrametricDist K] in
lemma thirdCase (h : R^3 = ‖(p:K)‖) : ‖u‖ < 1 := by
  have l : R^3 < R^2 := by
    rw [pow_succ R 2]
    exact mul_lt_of_lt_one_right (pow_pos d.pos 2) d.lt
  have g := d.pair.trans_lt (h.symm.trans_lt l)
  by_contra! a
  exact g.not_ge (le_mul_of_one_le_right (sq_nonneg R) (one_le_pow₀ a))
end Balance

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
variable {Y : ℕ → Vec K} {R M S : ℝ} {k i j : ℕ}

/-- The largest active lag wins ties. In the second and third cases
the equality or inequality on R is needed for the sharp additive loss. -/
theorem locate (c : Setup p x u) (o : Orbit p x u Y) (d : Balance p x u R)
    (a : Peak Y k R M i) :
    i = k ∨ (k ≤ i+1 ∧ ‖(p:K)‖ ≤ R^2) ∨ (k ≤ i+2 ∧ ‖(p:K)‖ = R^3) := by
  rcases d.hi.eq_or_lt with h|h
  · have g : R^3 * ‖third p x u‖ = ‖(p:K)‖ := by
      rw [thirdNorm c (d.thirdCase h),mul_one,h]
    exact .inr (.inr ⟨threeLast c o d.toScale a (d.firstLe c) (d.secondLe c) g,h.symm⟩)
  have g : R^3 * ‖third p x u‖ < ‖(p:K)‖ :=
    (mul_le_of_le_one_right (pow_pos d.pos 3).le (thirdLe c)).trans_lt h
  rcases d.pair.eq_or_lt with l|l
  · have e : R^2 * ‖u‖^p ≤ R^2 := mul_le_of_le_one_right (sq_nonneg R)
      (pow_le_one₀ (norm_nonneg _) c.hu)
    exact .inr (.inl ⟨twoLast c o d.toScale a (d.firstLe c) (d.secondEq c l) g,l.symm.trans_le e⟩)
  have e := (d.active.resolve_left h.ne).resolve_left l.ne
  exact .inl (oneLast c o d.toScale a (d.firstEq c e) (d.secondLt c l) g)

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K]
variable {p : ℕ} {x u : K}
open Real
open scoped Classical

/-- At zero use the finite sentinel 1, only for computing the maximum.
For p >= 5 this term cannot win. -/
def depth (p : ℕ) (x : K) : ℝ :=
  if x = 0 then 1 else log ‖x‖ / log ‖(p:K)‖

def rate (p : ℕ) (x u : K) :=
  max (max (1-p*depth p x) ((1-p*depth p u)/2)) (1/3)

def rad (p : ℕ) (x u : K) :=
  exp (rate p x u * log ‖(p:K)‖)

lemma lowerX (p : ℕ) (x u : K) : 1-p*depth p x ≤ rate p x u :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma lowerU (p : ℕ) (x u : K) : (1-p*depth p u)/2 ≤ rate p x u :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma lowerR (p : ℕ) (x u : K) : 1/3 ≤ rate p x u := le_max_right _ _

lemma rateCases (p : ℕ) (x u : K) :
    rate p x u = 1/3 ∨ rate p x u = (1-p*depth p u)/2 ∨ rate p x u = 1-p*depth p x := by
  unfold rate
  rcases le_total (max (1-p*depth p x) ((1-p*depth p u)/2)) (1/3) with a|a
  · exact .inl (max_eq_right a)
  rw [max_eq_left a]
  rcases le_total (1-p*depth p x) ((1-p*depth p u)/2) with b|b
  · exact .inr (.inl (max_eq_right b))
  · exact .inr (.inr (max_eq_left b))

variable [CharZero K]
lemma logNegP (c : Setup p x u) : log ‖(p:K)‖ < 0 := log_neg c.pos c.small

lemma depthNonneg (c : Setup p x u) {a : K} (l : ‖a‖ ≤ 1) : 0 ≤ depth p a := by
  unfold depth
  split
  · norm_num
  next => exact div_nonneg_of_nonpos (log_nonpos (norm_nonneg _) l) (logNegP c).le

lemma rateHigh (c : Setup p x u) : rate p x u ≤ 1 := by
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (depthNonneg c c.hx.le)
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (depthNonneg c c.hu)
  exact max_le (max_le (by linarith) (by linarith)) (by norm_num)

lemma logDepth (c : Setup p x u) {a : K} (ha : a ≠ 0) :
    depth p a * log ‖(p:K)‖ = log ‖a‖ := by
  simp only [depth,ha,↓reduceIte,div_mul_cancel₀ _ (logNegP c).ne]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K]
variable {p : ℕ} {x u : K}
open Real

omit [CharZero K] in
lemma radPos (p : ℕ) (x u : K) : 0 < rad p x u := exp_pos _

omit [CharZero K] in
lemma radLog (p : ℕ) (x u : K) : log (rad p x u) = rate p x u * log ‖(p:K)‖ :=
  log_exp _

lemma radScale (c : Setup p x u) : Scale p x (rad p x u) := by
  have a := radPos p x u
  have l := logNegP c
  refine ⟨a,?_,?_,?_⟩
  · exact exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by linarith [lowerR p x u]) l)
  · rw [← log_le_log_iff c.pos a,radLog]
    simpa only [one_mul] using mul_le_mul_of_nonpos_right (rateHigh c) l.le
  · rw [← log_le_log_iff (pow_pos a _) c.pos,log_pow,radLog]
    push_cast
    linarith only [mul_le_mul_of_nonpos_right (lowerR p x u) l.le]

lemma weightedLog (c : Setup p x u) {a : K} (h : a ≠ 0) (d : ℕ) :
    log ((rad p x u)^d * ‖a‖^p) =
      (d*rate p x u + p*depth p a)*log ‖(p:K)‖ := by
  have r := radPos p x u
  have b := norm_pos_iff.mpr h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,radLog,← logDepth c h]
  ring

lemma weightLe (c : Setup p x u) {a : K} {d : ℕ}
    (l : 1 ≤ d*rate p x u + p*depth p a) : (rad p x u)^d * ‖a‖^p ≤ ‖(p:K)‖ := by
  by_cases e : a = 0
  · rw [e,norm_zero,zero_pow c.prime.ne_zero,mul_zero]
    exact norm_nonneg _
  have r := radPos p x u
  have b := norm_pos_iff.mpr e
  rw [← log_le_log_iff (by positivity) c.pos,weightedLog c e]
  simpa only [one_mul] using mul_le_mul_of_nonpos_right l (logNegP c).le

lemma weightEq (c : Setup p x u) {a : K} {d : ℕ}
    (l : d*rate p x u + p*depth p a = 1) : (rad p x u)^d * ‖a‖^p = ‖(p:K)‖ := by
  have h : a ≠ 0 := by
    intro e
    simp only [depth,e,↓reduceIte] at l
    have t : (5:ℝ) ≤ p := by exact_mod_cast c.big
    linarith only [l,t,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
      (show (0:ℝ) ≤ rate p x u by linarith [lowerR p x u])]
  have r := radPos p x u
  have b := norm_pos_iff.mpr h
  apply log_injOn_pos (show 0 < (rad p x u)^d * ‖a‖^p by positivity) c.pos
  rw [weightedLog c h,l,one_mul]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K]
variable {p : ℕ} {x u : K}
open Real

theorem chooseRate (c : Setup p x u) : Balance p x u (rad p x u) := by
  refine ⟨radScale c,?_,?_,?_⟩
  · have a := weightLe (a:=x) (d:=1) c (by push_cast; linarith [lowerX p x u])
    simpa only [pow_one] using a
  · exact weightLe (d:=2) c (by push_cast; linarith [lowerU p x u])
  rcases rateCases p x u with a|a|a
  · left
    apply log_injOn_pos (pow_pos (radPos p x u) 3) c.pos
    rw [log_pow,radLog,a]
    push_cast
    ring
  · exact .inr (.inl (weightEq (d:=2) c (by push_cast; linarith)))
  · have w := weightEq (a:=x) (d:=1) c (by push_cast; linarith)
    exact .inr (.inr (by simpa only [pow_one] using w))

lemma rateCost {i k : ℕ} (c : Setup p x u)
    (e : i = k ∨ (k ≤ i+1 ∧ ‖(p:K)‖ ≤ (rad p x u)^2) ∨
      (k ≤ i+2 ∧ ‖(p:K)‖ = (rad p x u)^3)) :
    k*rate p x u ≤ i*rate p x u + 2/3 := by
  have t : 0 ≤ rate p x u := by linarith [lowerR p x u]
  have l := logNegP c
  rcases e with rfl|⟨a,b⟩|⟨a,b⟩
  · linarith
  · have h := log_le_log c.pos b
    rw [log_pow,radLog] at h
    push_cast at h
    have d : rate p x u ≤ 1/2 := by nlinarith
    have v : (k:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast a
    linarith only [d,mul_le_mul_of_nonneg_right v t]
  · have h := congrArg log b
    rw [log_pow,radLog] at h
    push_cast at h
    have d : rate p x u ≤ 1/3 := by nlinarith
    have v : (k:ℝ) ≤ (i:ℝ)+2 := by exact_mod_cast a
    linarith only [d,mul_le_mul_of_nonneg_right v t]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
open Real
variable {n : ℕ}

/-- Any common bound on the three last factorial-normalized entries.
No vanishing or contact hypothesis is needed in this statement. -/
theorem lastBound (c : Setup p x u) {M : ℝ}
    (a : ‖H x u n‖ ≤ M) (b : ‖H x u (n+1)‖ ≤ M) (d : ‖H x u (n+2)‖ ≤ M) :
    0 < M ∧ log M / log ‖(p:K)‖ ≤ 2/3 - (↑((n+2)/p:ℕ):ℝ)*rate p x u := by
  let k := (n+2)/p
  have h := backAll c.hx.le c.hu n a b d
  have m := h 0 (by omega)
  rw [hZero,norm_one] at m
  have pos := zero_lt_one.trans_le m
  have o := actualOrbit c.prime.pos x u
  obtain ⟨B,i,q⟩ := peakExists o k (rad p x u)
  have pay := rateCost c (locate c o (chooseRate c) q)
  have v : i*p ≤ n+2 := (Nat.le_div_iff_mul_le c.prime.pos).mp q.index
  have w : 1 ≤ rad p x u ^ i * M := q.one.trans (q.eq.ge.trans
    (mul_le_mul_of_nonneg_left (h _ v) (pow_pos (radPos p x u) i).le))
  have t := log_le_log zero_lt_one w
  rw [log_one,log_mul (pow_pos (radPos p x u) i).ne' pos.ne',log_pow,radLog] at t
  refine ⟨pos,(div_le_iff_of_neg (logNegP c)).mpr ?_⟩
  change (2/3 - (k:ℝ)*rate p x u)*log ‖(p:K)‖ ≤ _
  linarith only [t,mul_le_mul_of_nonpos_right pay (logNegP c).le]

lemma contactBound (c : Setup p x u) (a : Hit (n+2) x u) :
    0 < ‖H x u n‖ ∧ log ‖H x u n‖ / log ‖(p:K)‖ ≤
      2/3 - (↑((n+2)/p:ℕ):ℝ)*rate p x u := by
  have h := hMax a c.hx.le c.hu
  exact lastBound c le_rfl (h _ (by omega)) (h _ (by omega))

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
open Real
variable {n : ℕ}

omit [CharZero K] in
lemma facNorm (c : Setup p x u) (n : ℕ) :
    ‖fac K n‖ = ‖(p:K)‖ ^ (n.factorial.factorization p) := by
  have l := Nat.ordProj_mul_ordCompl_eq_self n.factorial p
  have e := congrArg (fun i : ℕ => (i:K)) l
  change (((p ^ n.factorial.factorization p) * ordCompl[p] n.factorial : ℕ):K) =
    fac K n at e
  rw [← e,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,c.cop
    (Nat.not_dvd_ordCompl c.prime (Nat.factorial_ne_zero n)),mul_one]

lemma facVal (c : Setup p x u) (n : ℕ) :
    log ‖fac K n‖ / log ‖(p:K)‖ =
      (↑(n/p:ℕ):ℝ) + Budget.val (n/p) p := by
  have l := log_neg c.pos c.small
  rw [facNorm c,log_pow,mul_div_cancel_right₀ _ l.ne,← Budget.splitVal c.prime]
  rfl

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x u : K}
open CubicHeat.Block CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
open Real
variable {n : ℕ}

/-- Equation (9). The log is only used on a nonzero second derivative.
Here and below k=n/p is unrestricted: even p^a dividing k is allowed. -/
theorem equationNine (c : Setup p x u) (hn : 2 ≤ n) (a : Hit n x u) :
    curvature n x u ≠ 0 ∧
    log ‖curvature n x u‖ / log ‖(p:K)‖ ≤
      (1-rate p x u)*(↑(n/p:ℕ):ℝ) + Budget.val (n/p) p + 2/3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨g,d⟩ := contactBound c a
  have fn := facNe (K:=K) (m+2)
  rw [jFactor]
  refine ⟨mul_ne_zero fn (norm_pos_iff.mp g),?_⟩
  rw [norm_mul,log_mul (norm_pos_iff.mpr fn).ne' g.ne',add_div,facVal c]
  linarith only [d]

/-- This is exactly the small-location predicate imported from the frozen budget. -/
theorem site (c : Setup p x u) (hn : 2 ≤ n) (a : Hit n x u) :
    Budget.Site n p (depth p u) (log ‖curvature n x u‖ / log ‖(p:K)‖) :=
  .inr ⟨rate p x u,lowerR p x u,lowerU p x u,(equationNine c hn a).2⟩

omit [IsUltrametricDist K] [CharZero K] in
lemma rateNonzero (p : ℕ) {x u : K} (h : x ≠ 0) (b : u ≠ 0) :
    rate p x u = max (max (1-p*(log ‖x‖/log ‖(p:K)‖))
      ((1-p*(log ‖u‖/log ‖(p:K)‖))/2)) (1/3) := by
  simp [rate,depth,h,b]

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.LiftBridge CubicHeat.Place CubicHeat.Contact Real
variable {n : ℕ} (p : ℕ) [hp : Fact p.Prime] {x u : PadicAlgCl p}

lemma atSmall (big : 5 ≤ p) (hn : 2 ≤ n) (hit : Hit n x u) (s : ‖x‖ < 1) :
    Setup p x u := by
  have small : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [baseNorm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  exact ⟨hp.out,big,small,s,(integralHit hit).2⟩

theorem localNine (big : 5 ≤ p) (hn : 2 ≤ n)
    (hit : Hit n x u) (s : ‖x‖ < 1) :
    curvature n x u ≠ 0 ∧
    log ‖curvature n x u‖ / log ((p:ℝ)⁻¹) ≤
      (1-rate p x u)*(↑(n/p:ℕ):ℝ) + Budget.val (n/p) p + 2/3 := by
  rw [← baseNorm p]
  exact equationNine (atSmall p big hn hit s) hn hit

theorem localSite (big : 5 ≤ p) (hn : 2 ≤ n)
    (hit : Hit n x u) (s : ‖x‖ < 1) (nz : u ≠ 0) :
    Budget.Site n p (log ‖u‖ / log ((p:ℝ)⁻¹))
      (log ‖curvature n x u‖ / log ((p:ℝ)⁻¹)) := by
  have a := site (atSmall p big hn hit s) hn hit
  simpa only [depth,nz,↓reduceIte,baseNorm] using a

end
end CubicHeat.JetBound
end
section

namespace CubicHeat.JetBound
noncomputable section
open CubicHeat.Place Polynomial Real
variable {F : Type*} [Field F] {n : ℕ} {a v : F} (p : ℕ) [hp : Fact p.Prime]

/-- The original polynomial, its actual second derivative and a single embedding.
There is no second contact and no upper bound on the quotient. -/
theorem atEmbedding (big : 5 ≤ p) (hn : 2 ≤ n) (f : F →+* PadicAlgCl p)
    (a0 : CubicHeat.Place.Contact n a v) (small : ‖f a‖ < 1) :
    let J := f ((derivative (derivative (poly v n))).eval a)
    J ≠ 0 ∧ log ‖J‖ / log ((p:ℝ)⁻¹) ≤
      (1-rate p (f a) (f v))*(↑(n/p:ℕ):ℝ) + Budget.val (n/p) p + 2/3 := by
  dsimp only
  rw [mappedSecond]
  exact localNine p big hn ((transport f).mp a0) small

theorem embeddingSite (big : 5 ≤ p) (hn : 2 ≤ n) (f : F →+* PadicAlgCl p)
    (a0 : CubicHeat.Place.Contact n a v) (small : ‖f a‖ < 1) (nz : v ≠ 0) :
    let J := f ((derivative (derivative (poly v n))).eval a)
    Budget.Site n p (log ‖f v‖ / log ((p:ℝ)⁻¹)) (log ‖J‖ / log ((p:ℝ)⁻¹)) := by
  dsimp only
  rw [mappedSecond]
  exact localSite p big hn ((transport f).mp a0) small (by rwa [Ne,map_eq_zero_iff _ f.injective])

end
end CubicHeat.JetBound
end
