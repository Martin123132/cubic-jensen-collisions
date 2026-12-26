import Loss

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def bp (b d : ℂ) : ℂ[X] :=
  3 * X^6 - C (9*b) * X^4 - C (12*d) * X^3 - C (27*b^2) * X^2 +
    C (108*b*d) * X - C (135*b^3 + 18*d^2)

def ap (b d : ℂ) : ℂ[X] := X^3 + C (6*b) * X + C (8*d)

variable {b d t : ℂ}

theorem evalB (b d x : ℂ) : (bp b d).eval x = block b d x := by
  simp [bp,block,U,V]; ring

theorem evalA (b d x : ℂ) : (ap b d).eval x = origin b d x := by
  simp [ap,origin]

theorem evalSpeed (b d x : ℂ) : (derivative (bp b d)).eval x = speed b d x := by
  simp [bp,derivative_mul,derivative_pow,speed,U,V]
  ring

theorem degB (b d : ℂ) : (bp b d).natDegree = 6 := by
  unfold bp
  compute_degree!

theorem nzB (b d : ℂ) : bp b d ≠ 0 := by
  intro h
  have := degB b d
  simp [h] at this

theorem usable_order (h : Usable b d t) : (bp b d).rootMultiplicity t = 1 := by
  have pos := (rootMultiplicity_pos (nzB b d) (x := t)).mpr (by
    rw [IsRoot.def, evalB]; exact h.1)
  have le : ¬ 1 < (bp b d).rootMultiplicity t := by
    intro hi
    have hi' := isRoot_iterate_derivative_of_lt_rootMultiplicity hi
    rw [Function.iterate_one, IsRoot.def, evalSpeed] at hi'
    exact h.2.2 hi'
  omega

theorem exact_order (p q : ℂ[X]) (a : ℂ) (n : ℕ) (hp : p = q * (X - C a)^n)
    (hq : q.eval a ≠ 0) : p.rootMultiplicity a = n := by
  have hn : q ≠ 0 := by intro he; simp [he] at hq
  rw [hp,rootMultiplicity_mul_X_sub_C_pow hn,rootMultiplicity_eq_zero hq,zero_add]

theorem lost_bound (h0 : b ≠ 0 ∨ d ≠ 0) (h : Lost b d t) :
    (bp b d).rootMultiplicity t ≤ 3 := by
  have ht : t ≠ 0 := by
    intro he
    subst t
    rcases h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;> simp [u,v] at h0
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let q : ℂ[X] := 3*X^3 + C (9*t)*X^2 + C (15*t^2)*X + C (13*t^3)
    apply le_of_eq
    apply exact_order _ q
    · apply Polynomial.funext; intro x; simp [evalB,block,U,V,q]; ring
    · have : q.eval t = 40*t^3 := by simp [q]; ring
      rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  · let q : ℂ[X] := 3*X^4 + C (6*t)*X^3 + C (27*t^2/2)*X^2 + C (18*t^3)*X + C (63*t^4/4)
    apply le_trans _ (show 2 ≤ (3:ℕ) by decide)
    apply le_of_eq
    apply exact_order _ q
    · apply Polynomial.funext; intro x; simp [evalB,block,U,V,q]; ring
    · have : q.eval t = (225/4)*t^4 := by simp [q]; ring
      rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  · let q : ℂ[X] := C (3/64 : ℂ) * (64*X^5 + C (64*t)*X^4 + C (40*t^2)*X^3 +
        C (96*t^3)*X^2 + C (87*t^4)*X + C (24*t^5))
    apply le_trans _ (show 1 ≤ (3:ℕ) by decide)
    apply le_of_eq
    apply exact_order _ q
    · apply Polynomial.funext; intro x; simp [evalB,block,U,V,q]; ring
    · have : q.eval t = (1125/64)*t^5 := by simp [q]; ring
      rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)

theorem three_times (h0 : b ≠ 0 ∨ d ≠ 0) :
    ∃ t₁ t₂ t₃, Usable b d t₁ ∧ Usable b d t₂ ∧ Usable b d t₃ ∧
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  classical
  let S := (bp b d).roots
  let G := S.filter (Usable b d)
  let D := S.filter (fun x => ¬ Usable b d x)
  have bad : ∀ x ∈ D, Lost b d x := by
    intro x hx
    obtain ⟨hr,hn⟩ := Multiset.mem_filter.mp hx
    have hz := (mem_roots (nzB b d)).mp hr
    rw [IsRoot.def,evalB] at hz
    exact lost_of_not_usable hz hn
  have nd : G.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    by_cases h : Usable b d x
    · simp only [G,Multiset.count_filter,ite_eq_left h,S,count_roots,usable_order h,le_refl]
    · simp [G,h]
  have bound : D.card ≤ 3 := by
    by_cases h : ∃ x, x ∈ D
    · obtain ⟨x,hx⟩ := h
      have hf : D.filter (fun y => y = x) = D :=
        Multiset.filter_eq_self.mpr fun y hy => (bad y hy).unique (bad x hx)
      rw [← hf, Multiset.filter_eq',Multiset.card_replicate]
      have hu := (Multiset.mem_filter.mp hx).2
      simp only [D,Multiset.count_filter,ite_eq_left hu,S,count_roots]
      exact lost_bound h0 (bad x hx)
    · have he : D = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => h ⟨x,hx⟩)
      simp [he]
  have total : G.card + D.card = 6 := by
    rw [← Multiset.card_add,show G + D = S from Multiset.filter_add_not _ _]
    exact (IsAlgClosed.splits (bp b d)).natDegree_eq_card_roots.symm.trans (degB b d)
  have big : 2 < G.toFinset.card := by rw [Multiset.toFinset_card_of_nodup nd]; omega
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp big
  have ok : ∀ x ∈ G.toFinset, Usable b d x :=
    fun _ hx => (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)).2
  exact ⟨x,y,z,ok x hx,ok y hy,ok z hz,hxy,hxz,hyz⟩

end Timing
