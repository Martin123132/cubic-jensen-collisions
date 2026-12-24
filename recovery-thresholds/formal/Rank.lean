import Catalan
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
open Finset
noncomputable section
namespace InverseI3

variable {N L d : ℕ}

def oddRow (h : 2*d ≤ L+1) (i : Fin d) : Fin L := ⟨2*i.val,by omega⟩
def minor (A : Matrix (Fin L) (Fin N) ℂ) (h : 2*d ≤ L+1) (hd : d ≤ N) :=
  A.submatrix (oddRow h) (Fin.castLE hd)

theorem odd_det {A : Matrix (Fin L) (Fin N) ℂ} {v : ℕ → ℂ}
    (hz : ∀ (i : Fin L) (j : Fin N), i.val ≤ 2*j.val → A i j = if i.val = 2*j.val then v j.val else 0)
    (h : 2*d ≤ L+1) (hd : d ≤ N) :
    (minor A h hd).det = ∏ i : Fin d, v i.val := by
  have ht : (minor A h hd).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [minor,Matrix.submatrix_apply]
    rw [hz _ _ (by simp [oddRow]; omega),ite_eq_right (by simp [oddRow];omega)]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply prod_congr rfl
  intro i _
  simp only [minor,Matrix.submatrix_apply]
  rw [hz _ _ (by simp [oddRow])]
  simp [oddRow]


theorem rank_rule {A : Matrix (Fin L) (Fin N) ℂ} {v : ℕ → ℂ}
    (hz : ∀ (i : Fin L) (j : Fin N), i.val ≤ 2*j.val →
      A i j = if i.val = 2*j.val then v j.val else 0)
    (hv : ∀ i : ℕ, v i ≠ 0) : A.rank = min N ((L+1)/2) := by
  let D := min N ((L+1)/2)
  have hd : D ≤ N := min_le_left _ _
  have h : 2*D ≤ L+1 := by unfold D;omega
  apply le_antisymm
  · let s := univ.map (Fin.castLEEmb hd)
    have e : s.card = D := by simp [s]
    change A.rank ≤ D
    rw [← A.rank_transpose,← e]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro j hj
    have hj' : D ≤ j.val := by
      by_contra! h'
      exact hj (mem_map.mpr ⟨⟨j.val,h'⟩,mem_univ _,Fin.ext rfl⟩)
    funext i
    change A i j = 0
    have lt : i.val < 2*j.val := by unfold D at hj';omega
    rw [hz i j lt.le,ite_eq_right lt.ne]
  · have unit : IsUnit (minor A h hd) := by
      rw [Matrix.isUnit_iff_isUnit_det,odd_det hz,isUnit_iff_ne_zero]
      exact prod_ne_zero_iff.mpr fun i _ => hv i.val
    have le := A.rank_submatrix_le (oddRow h) (Fin.castLE hd)
    change (minor A h hd).rank ≤ A.rank at le
    rw [Matrix.rank_of_isUnit _ unit,Fintype.card_fin] at le
    exact le


def pivot (a : ℂ) (d : ℕ) := (catalan d:ℂ)*a^d

theorem pivot_ne {a : ℂ} (ha : a ≠ 0) (d : ℕ) : pivot a d ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ ha)
  have h : catalan d ≠ 0 := fun hh => by
    have he := succ_mul_catalan_eq_centralBinom d
    rw [hh,mul_zero] at he
    exact (Nat.ne_of_gt (Nat.centralBinom_pos d)) he.symm
  exact_mod_cast h

/-- Rows c_1 through c_L, columns b_2 through b_n. -/
def jac (n L : ℕ) (t a : ℂ) : Matrix (Fin L) (Fin (n-1)) ℂ :=
  Matrix.of fun i j => deriv (fun s =>
    measurement n (move (cubic n t a) (j.val+2) s) (i.val+1)) 0

variable {n : ℕ}
theorem entries (hn : 3 ≤ n) (t a : ℂ) (i : Fin L) (j : Fin (n-1))
    (hi : i.val ≤ 2*j.val) :
    jac n L t a i j = if i.val = 2*j.val then pivot a j.val else 0 := by
  have e := equation_eleven t a hn (by omega : 2 ≤ j.val+2)
    (by omega) (i.val+1) (by omega)
  rw [jac,Matrix.of_apply,e.deriv,Nat.add_sub_cancel,pivot]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem prefix_rank (hn : 3 ≤ n) (L : ℕ) (_hL : L ≤ n*(n-1)/2)
    (t a : ℂ) (ha : a ≠ 0) :
    (jac n L t a).rank = min (n-1) ((L+1)/2) :=
  rank_rule (entries hn t a) (pivot_ne ha)

theorem odd_determinant (hn : 3 ≤ n) (t a : ℂ) :
    (minor (d:=n-1) (jac n (2*n-3) t a) (by omega) le_rfl).det =
      ∏ i : Fin (n-1), (catalan i.val:ℂ)*a^i.val :=
  odd_det (entries hn t a) _ _

theorem top_ne (n : ℕ) : top n ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero i)

end InverseI3
