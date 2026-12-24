import J03Assembly

namespace CubicHeat.Sieve

open CubicHeat.Orbit
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

def composite (n : ℕ) : List ℕ → Bool
  | [] => true
  | d::ds => decide (1<d) && decide (d<n) && n%d == 0 && composite (n-1) ds

lemma excludes {n p : ℕ} {a : List ℕ} (ok : composite n a = true)
    (hp : p.Prime) (l : p ≤ n) : a.length ≤ n-p := by
  induction a generalizing n with
  | nil => simp
  | cons d ds ih =>
    rw [composite,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,beq_iff_eq] at ok
    have ne : p ≠ n := by
      rintro rfl
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero ok.1.2) with h|h <;> omega
    have := ih ok.2 (by omega)
    rw [List.length_cons]
    omega

def factors : List ℕ :=
  [2,3,2,347,2,5,2,3,2,19,2,1459,2,3,2,5,2,1301,2,
    3,2,113,2,17539,2,3,2,11,2,2297,2,3,2,7,2,5,2,3,
    2,43,2,71,2,3,2,5,2,7,2,3,2,41,2,17,2,3,2,
    31,2,13,2,3,2,83,2,5,2,3,2,12413,2,11,2,3,2,5,
    2,173,2,3,2,281,2,12037,2,3,2,17,2,7,2,3,2,11,2,
    5,2,3,2,1987,2,241,2,3,2,5,2,23,2,3,2,13,2,7283,
    2,3,2,7,2,31,2,3,2,19,2,5,2,3,2,19979,2,7,2,
    3,2,5,2,11,2,3,2,389,2,179,2,3,2,47,2,967,2,3,
    2,23,2,5,2,3,2,7,2,19,2,3,2,5,2,59,2,3,2,
    89,2,7,2,3,2,6247,2,2729,2,3,2,71,2,5,2,3,2,13,
    2,557,2,3,2,5,2,53,2,3,2,7,2,11,2,3,2,239,2,
    12043,2,3,2,5573,2,5,2,3,2,103,2,67,2,3,2,5,2,12637,
    2,3,2,769,2,81973,2,3,2,19,2,29,2,3,2,7,2,5,2,
    3,2,229,2,653,2,3,2,5,2,7,2,3,2,1523,2,613,2,3,
    2,13,2,11,2,3,2,773,2,5,2,3,2,9733,2,97,2,3,2,
    5,2,257,2,3,2,11,2,13,2,3,2,29,2,7,2,3,2,53,
    2,5,2,3,2,283,2,7243,2,3,2,5,2,1453,2,3,2,631,2,
    61,2,3,2,7,2,617,2,3,2,6269,2,5,2,3,2,149,2,7,
    2,3,2,5,2,313,2,3,2,19,2,55819,2,3,2,11,2,17,2,
    3,2,101,2,5,2,3,2,7,2,13,2,3,2,5,2,547,2,3,
    2]

theorem edgeData : composite 10726905040 factors = true ∧ factors.length = 381 :=
  by decide +kernel

theorem fail380 : ¬Window 10726905040 380 := by
  rintro ⟨p,pr,div,le⟩
  have h := Nat.mod_add_div 10726905040 p
  rw [div,mul_one] at h
  have r := excludes edgeData.1 pr (by omega)
  rw [edgeData.2] at r
  omega

def clean (n start : ℕ) : ℕ → Bool
  | 0 => n%start != 0
  | d+1 => clean n start d && clean n (start+2^d) d

lemma clean_spec {n : ℕ} (b d : ℕ) (ok : clean n b d = true)
    (j : ℕ) (l : b ≤ j) (r : j < b+2^d) : ¬ j ∣ n := by
  induction d generalizing b with
  | zero =>
    rw [clean,bne_iff_ne] at ok
    have z : j=b := by simp at r;omega
    subst j
    exact fun c => ok (Nat.mod_eq_zero_of_dvd c)
  | succ d ih =>
    rw [clean,Bool.and_eq_true] at ok
    rw [pow_succ] at r
    by_cases h : j < b+2^d
    · exact ih b ok.1 l h
    exact ih _ ok.2 (by omega) (by omega)

theorem precedingPrime : Nat.Prime 10726904659 := by
  have good : clean 10726904659 2 17 = true := by decide +kernel
  by_contra h
  have r := Nat.minFac_sq_le_self (by decide) h
  have t := (Nat.minFac_prime (by decide : 10726904659 ≠ 1)).two_le
  apply clean_spec 2 17 good _ t _ (Nat.minFac_dvd _)
  change Nat.minFac 10726904659 < 131074
  nlinarith

theorem exact381 (d : ℕ) : Window 10726905040 d ↔ 381 ≤ d := by
  constructor
  · rintro ⟨p,h,g,l⟩
    by_contra! b
    exact fail380 ⟨p,h,g,by omega⟩
  exact fun h => ⟨10726904659,precedingPrime,by decide,h⟩

end CubicHeat.Sieve
