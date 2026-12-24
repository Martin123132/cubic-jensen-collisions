import Assembly
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open InverseI2 (Vec)
variable {N n m : ℕ}

def pick (N : ℕ) (b : ℕ → ℂ) : Vec N := fun j => b (j.val+2)
def raw (v : Vec N) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | j+2 => if p : j<N then v ⟨j,p⟩ else 0

def reflect (v : Vec N) : Vec N := fun j => (-1:ℂ)^(j.val+2) * v j

def star (n : ℕ) (t a : ℂ) := pick (n-1) (cubic n t a)

theorem unpack {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1=0)
    (tail : ∀ j, N+1 < j → b j = 0) : raw (pick N b) = b := by
  funext i
  match i with
  | 0 => exact b0.symm
  | 1 => exact b1.symm
  | j+2 =>
    by_cases h : j < N
    · simp [raw,pick,h]
    · simp [raw,h,tail _ (by omega : N+1<j+2)]

theorem raw_star (hn : 3 ≤ n) (t a : ℂ) : raw (star n t a) = cubic n t a := by
  apply unpack (cubic_zero _ _ _) (cubic_one _ _ _)
  intro j hj
  simp [cubic,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n<j)]

theorem raw_shifted (t a : ℂ) (p : ℂ × Vec m) :
    raw (pick (m+2) (shiftedInput t a p)) = shiftedInput t a p := by
  apply unpack
  · simp [shiftedInput,move,centre_zero]
  · simp [shiftedInput,move,centre_one]
  · intro j hj
    simp [shiftedInput,move,show j ≠ m+3 by omega,centre,fromLog,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m+3 < j)]

theorem cubic_witness (t a : ℂ) (ha : a ≠ 0) (y : Vec m) :
    centre t a y 3 ≠ 0 := by
  let k := coords t a y
  have k0 : k 0 = 0 := by unfold k; rw [coords_low _ _ _ _ (by omega)];rfl
  have k1 : k 1 = 0 := by unfold k; rw [coords_low _ _ _ _ (by omega)];rfl
  have k3 : k 3 = a := by unfold k; rw [coords_low _ _ _ _ (by omega)];rfl
  have h := ecs_sum k0 3
  have lo : ecs k 1=0 := by simp [ecs,k1]
  norm_num [sum_range_succ,k0,k1,k3,lo,show ecs k 0=1 by rw [ecs]] at h
  have nz : ecs k 3 ≠ 0 := fun hh => ha (by rw [hh,mul_zero] at h;exact h)
  have e : (m+3).descFactorial 3 ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  exact mul_ne_zero (by exact_mod_cast e : (((m+3).descFactorial 3:ℕ):ℂ) ≠ 0) nz


def pairMap (t a : ℂ) (p : ℂ × Vec m) : Vec (m+2) := pick (m+2) (shiftedInput t a p)

theorem genuine (t a d : ℂ) (ha : a ≠ 0) (y : Vec m) :
    pairMap t a (d,y) ≠ reflect (pairMap t a (-d,y)) := by
  intro he
  have hh := congrFun he (⟨1,by omega⟩ : Fin (m+2))
  change centre t a y 3 + (if 3=m+3 then d else 0) =
    (-1:ℂ)^3 * (centre t a y 3 + if 3=m+3 then -d else 0) at hh
  apply cubic_witness t a ha y
  split_ifs at hh <;> linear_combination hh / 2

theorem pair_cont (t a : ℂ) (m : ℕ) :
    Continuous (pairMap (m:=m) t a) := by
  apply continuous_pi
  intro i
  exact ((centre_smooth t a m (i.val+2)).continuous.comp continuous_snd).add
    (show Continuous (fun p : ℂ × Vec m => if i.val+2=m+3 then p.1 else 0) from by
      by_cases e : i.val+2=m+3
      · simp only [ite_eq_left e];exact continuous_fst
      · simp only [ite_eq_right e];exact continuous_const)

theorem pair_zero (t a : ℂ) (m : ℕ) :
    pairMap t a (0 : ℂ × Vec m) = star (m+3) t a := by
  ext j
  simp [pairMap,star,pick,shiftedInput,move,coord_base]

/-- Arbitrarily close, genuinely distinct and non-reflected sources with the exact
    first distinguishing row. No regularity or realizability hypotheses on the data. -/
theorem nonuniqueness (hn : 3 ≤ n) (t a : ℂ) (ha : a ≠ 0)
    (U : Set (Vec (n-1))) (hU : U ∈ 𝓝 (star n t a)) :
    ∃ v ∈ U, ∃ w ∈ U, v ≠ w ∧ v ≠ reflect w ∧
      (∀ r, r < 2*n-3 → measurement n (raw v) r = measurement n (raw w) r) ∧
      measurement n (raw v) (2*n-3) ≠ measurement n (raw w) (2*n-3) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  have nb : (pairMap (m:=m) t a) ⁻¹' U ∈ 𝓝 0 := by
    apply (pair_cont t a m).continuousAt.preimage_mem_nhds
    rwa [pair_zero]
  obtain ⟨d,y,_,hp,hm,he,hl⟩ := shifted_pairs m t a ha _ nb
  have last : measurement (m+3) (raw (pairMap t a (d,y))) (2*(m+3)-3) ≠
      measurement (m+3) (raw (pairMap t a (-d,y))) (2*(m+3)-3) := by
    rw [pairMap,pairMap,raw_shifted,raw_shifted,show 2*(m+3)-3=2*m+3 by omega]
    exact hl
  refine ⟨pairMap t a (d,y),hp,pairMap t a (-d,y),hm,
    fun h => last (by rw [h]),genuine t a d ha y,fun r hr => ?_,last⟩
  rw [pairMap,pairMap,raw_shifted,raw_shifted]
  exact he r (by omega)

end InverseI4
