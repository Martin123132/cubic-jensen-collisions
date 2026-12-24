import Classification
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

variable {v w : Vec (n-1)}

/-- The same counterexample works against every shorter prefix. It only changes
    the constant term, and is neither the source nor its reflection. -/
theorem constant_alternative (hn : 3 ≤ n) (v : Vec (n-1)) :
    ∃ w, Before n (raw v) (raw w) ∧ w ≠ v ∧ w ≠ reflect v ∧
      ∀ L, L < n → recordPrefix n L v = recordPrefix n L w := by
  let b := raw v
  let z : ℂ := if b n=0 then 1 else 0
  let c := move b n (z-b n)
  have hc : Good c := (raw_good v).shift (by omega) _
  have same : Before n b c := before_move b n _
  have a := raw_pick hc n
  have val : raw (pick (n-1) c) n = z := by
    rw [← a n (by omega)]
    simp [c,move]
  have keep := same.chain a (by omega)
  refine ⟨pick (n-1) c,keep,?_,?_,fun L hL => prefix_iff.mpr ?_⟩
  · intro e
    rw [e] at val
    change b n=z at val
    unfold z at val
    split at val <;> simp_all
  · intro e
    rw [e,raw_reflect,mirror] at val
    change (-1:ℂ)^n*b n=z at val
    unfold z at val
    split at val
    · rename_i he
      simp [he] at val
    · rename_i he
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) he val
  · intro i _ hi
    exact tail_independent (raw_good v) keep hn (by omega) n

theorem shorter_fails (hn : 3 ≤ n) (v : Vec (n-1)) (hk : k < n) :
    ¬ Identifies n k v := by
  obtain ⟨w,_,ne,nr,h⟩ := constant_alternative hn v
  intro g
  exact nr ((g w (h k hk)).resolve_left ne)

theorem through_n (hn : 3 ≤ n) (v : Vec (n-1)) (hk : k ≤ n) :
    Identifies n k v ↔ k=n ∧ Sparse n (raw v) := by
  rcases hk.lt_or_eq with h|rfl
  · simp [shorter_fails hn v h,h.ne]
  · simp [classification hn]

theorem sparse_threshold (hn : 3 ≤ n) (hs : Sparse n (raw v)) (_hk : k ≤ n*(n-1)/2) :
    Identifies n k v ↔ n ≤ k := by
  constructor
  · intro e
    exact le_of_not_gt (fun h => shorter_fails hn v h e)
  · intro h w e
    apply (classification hn v).mpr hs w
    apply prefix_iff.mpr
    intro i lo hi
    exact (prefix_iff.mp e) i lo (hi.trans h)

theorem star_sparse (hn : 3 ≤ n) (t a : ℂ) : Sparse n (raw (star n t a)) := by
  rw [raw_star hn]
  have at3 {i : ℕ} (h : Active n (cubic n t a) i) : i=3 := by
    rcases h with ⟨hi,hi',nz⟩
    rw [logs_cubic _ _ _ hi',logs,ite_eq_right (by omega)] at nz
    by_contra ne
    simp [ne] at nz
  by_cases z : a=0
  · left
    intro i h
    have e := h.2.2
    rw [logs_cubic _ _ _ h.2.1,at3 h] at e
    simp [logs,z] at e
  · right
    exact ⟨3,⟨le_rfl,hn,by rw [logs_cubic _ _ _ hn];simpa [logs]⟩,
      ⟨1,rfl⟩,fun _ => at3⟩

theorem star_reflected (hn : 3 ≤ n) (t a : ℂ) :
    reflect (star n t a) = star n t (-a) := by
  apply agree_iff.mp
  rw [raw_reflect,raw_star hn,raw_star hn]
  have good (y : ℂ) : Good (cubic n t y) := ⟨cubic_zero _ _ _,cubic_one _ _ _⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i=0
    · rw [e,(good a).mir.zero,(good (-a)).zero]
    apply slot_from_log (good (-a)) (good a).mir (fun j hj => ih j hj (by omega))
      (by omega) (show i ≤ n by omega)
    rw [k_mirror (good a),logs_cubic _ _ _ (by omega),logs_cubic _ _ _ (by omega)]
    by_cases hi2 : i=2
    · norm_num [logs,hi2]
    by_cases hi3 : i=3
    · norm_num [logs,hi3]
    simp [logs,hi2,hi3]

/-- The fibre of the sparse data (1,3,4,...,n), with no promise on the competitor. -/
theorem exact_fibre (hn : 3 ≤ n) (t a : ℂ) (w : Vec (n-1)) :
    sparseRecord n (star n t a) = sparseRecord n w ↔ w=star n t a ∨ w=star n t (-a) := by
  rw [sparse_prefix hn,prefix_fibre hn (star_sparse hn t a),star_reflected hn]

/-- Fixed-source identification, distinct from neighbourhood injectivity. -/
theorem fixed_threshold (hn : 3 ≤ n) (t a : ℂ) (hk : k ≤ n*(n-1)/2) :
    Identifies n k (star n t a) ↔ n ≤ k :=
  sparse_threshold hn (star_sparse hn t a) hk

end InverseI5
