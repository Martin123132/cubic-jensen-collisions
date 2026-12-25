import Cases
import Points

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K]


lemma flip3 (a b c d : K) : r3 (-a) b (-c) d = r3 a b c d := by
  unfold r3
  grind only

lemma flip4 (a b c d : K) : r4 (-a) b (-c) d = r4 a b c d := by
  unfold r4
  grind only

lemma flip5 (a b c d : K) : r5 (-a) b (-c) d = r5 a b c d := by
  unfold r5
  grind only

lemma flip6 (a b c d : K) : r6 (-a) b (-c) d = r6 a b c d := by
  unfold r6
  grind only

lemma flip7 (a b c d : K) : r7 (-a) b (-c) d = r7 a b c d := by
  unfold r7
  grind only

lemma flip8 (a b c d : K) : r8 (-a) b (-c) d = r8 a b c d := by
  unfold r8
  grind only

lemma flip9 (a b c d : K) : r9 (-a) b (-c) d = r9 a b c d := by
  unfold r9
  grind only

lemma flip10 (a b c d : K) : r10 (-a) b (-c) d = r10 a b c d := by
  unfold r10
  grind only

lemma flip11 (a b c d : K) : r11 (-a) b (-c) d = r11 a b c d := by
  unfold r11
  grind only

lemma flip12 (a b c d : K) : r12 (-a) b (-c) d = r12 a b c d := by
  unfold r12
  grind only

lemma flip13 (a b c d : K) : r13 (-a) b (-c) d = r13 a b c d := by
  unfold r13
  grind only

lemma flip14 (a b c d : K) : r14 (-a) b (-c) d = r14 a b c d := by
  unfold r14
  grind only

lemma flip15 (a b c d : K) : r15 (-a) b (-c) d = r15 a b c d := by
  unfold r15
  grind only

lemma scale3 (l b c d : K) :
    r3 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^6 * r3 1 b c d := by
  unfold r3
  grind only

lemma scale4 (l b c d : K) :
    r4 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^8 * r4 1 b c d := by
  unfold r4
  grind only

lemma scale5 (l b c d : K) :
    r5 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^10 * r5 1 b c d := by
  unfold r5
  grind only

lemma scale6 (l b c d : K) :
    r6 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^12 * r6 1 b c d := by
  unfold r6
  grind only

lemma scale7 (l b c d : K) :
    r7 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^14 * r7 1 b c d := by
  unfold r7
  grind only

lemma scale8 (l b c d : K) :
    r8 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^16 * r8 1 b c d := by
  unfold r8
  grind only

lemma scale9 (l b c d : K) :
    r9 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^18 * r9 1 b c d := by
  unfold r9
  grind only

lemma scale10 (l b c d : K) :
    r10 (l^3) (l^4*b) (l^5*c) (l^6*d) = l^20 * r10 1 b c d := by
  unfold r10
  grind only

lemma ten_flip {a b c d A B E D : K} (h : Ten a b c d A B E D) :
    Ten a b c d (-A) B (-E) D := by
  constructor
  · rw [flip3,h.h3]
  · rw [flip4,h.h4]
  · rw [flip5,h.h5]
  · rw [flip6,h.h6]
  · rw [flip7,h.h7]
  · rw [flip8,h.h8]
  · rw [flip9,h.h9]
  · rw [flip10,h.h10]

lemma ten_shrink {l b c d B E D : K} (hl : l ≠ 0)
    (h : Ten (l^3) (l^4*b) (l^5*c) (l^6*d) (l^3) (l^4*B) (l^5*E) (l^6*D)) :
    Ten 1 b c d 1 B E D := by
  constructor
  · have hi := h.h3
    rw [scale3,scale3] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h4
    rw [scale4,scale4] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h5
    rw [scale5,scale5] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h6
    rw [scale6,scale6] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h7
    rw [scale7,scale7] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h8
    rw [scale8,scale8] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h9
    rw [scale9,scale9] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi
  · have hi := h.h10
    rw [scale10,scale10] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hl) hi

/-- A common heat translation and nonzero dilation of the two exceptional
sextics. Only the second member needs the optional reflection. -/
def Exceptional (p q : K[X]) : Prop :=
  ∃ t l v : K, l ≠ 0 ∧ v^2 = -21 ∧
    p = F t (l^3) 0 0 (l^6*v) ∧
    (q = F t (l^3) 0 0 (-(l^6*v)) ∨ q = F t (-(l^3)) 0 0 (-(l^6*v)))

lemma exceptional_distinct {p q : K[X]} [CharZero K] (h : Exceptional p q) :
    ¬ Mirrors p q := by
  obtain ⟨t,l,v,hl,hv,rfl,hq⟩ := h
  have hne : l^6*v ≠ 0 := mul_ne_zero (pow_ne_zero _ hl)
    (by intro hz; rw [hz] at hv; norm_num at hv)
  rintro (rfl | rfl) <;> try rw [flip] at hq
  all_goals rcases hq with hq | hq <;>
    have han := (unique_F hq).2.2.2.2 <;> exact hne (by linear_combination han/2)

variable [CharZero K]

lemma normalized_pair (roots : ∀ a : K, ∃ l, l^3 = a)
    {a b c d B E D : K} (ha : a ≠ 0) (h : Ten a b c d a B E D) :
    (B=b ∧ E=c ∧ D=d) ∨
    ∃ l v : K, l ≠ 0 ∧ v^2 = -21 ∧ a=l^3 ∧ b=0 ∧ c=0 ∧ d=l^6*v ∧
      B=0 ∧ E=0 ∧ D = -(l^6*v) := by
  obtain ⟨l,rfl⟩ := roots a
  have hl : l ≠ 0 := by intro e; apply ha; simp [e]
  have ex (x : K) (i : ℕ) : ∃ y, x = l^i*y :=
    ⟨x/l^i, (mul_div_cancel₀ x (pow_ne_zero i hl)).symm⟩
  obtain ⟨b',rfl⟩ := ex b 4
  obtain ⟨c',rfl⟩ := ex c 5
  obtain ⟨d',rfl⟩ := ex d 6
  obtain ⟨B',rfl⟩ := ex B 4
  obtain ⟨E',rfl⟩ := ex E 5
  obtain ⟨D',rfl⟩ := ex D 6
  rcases normalized (ten_shrink hl h) with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,hd⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  · right
    exact ⟨l,d',hl,hd,rfl,mul_zero _,mul_zero _,rfl,mul_zero _,mul_zero _,mul_neg _ _⟩

theorem algebraic_classification (roots : ∀ a : K, ∃ l, l^3 = a) (t : K)
    {a b c d A B E D : K} (h : Ten a b c d A B E D) :
    Mirrors (F t a b c d) (F t A B E D) ∨ Exceptional (F t a b c d) (F t A B E D) := by
  have h3 := h.h3
  unfold r3 at h3
  have hs : A^2 = a^2 := by linear_combination -h3/20
  by_cases ha : a = 0
  · subst a
    have he : A = 0 := sq_eq_zero_iff.mp (by simpa using hs)
    subst A
    obtain ⟨rfl,hE,rfl⟩ := zero_lane h
    left
    rcases hE with rfl | rfl
    · exact .inl rfl
    right
    rw [flip, neg_zero]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | rfl
  · rcases normalized_pair roots ha h with ⟨rfl,rfl,rfl⟩ |
      ⟨l,v,hl,hv,ha',hb,hc,hd,hB,hE,hD⟩
    · exact .inl (.inl rfl)
    right
    exact ⟨t,l,v,hl,hv,by rw [ha',hb,hc,hd],.inl (by rw [ha',hB,hE,hD])⟩
  · have he := ten_flip h
    rw [neg_neg] at he
    rcases normalized_pair roots ha he with ⟨hB,hE,hD⟩ |
      ⟨l,v,hl,hv,ha',hb,hc,hd,hB,hE,hD⟩
    · exact .inl (.inr (by rw [flip,hB,hD,← hE,neg_neg]))
    right
    exact ⟨t,l,v,hl,hv,by rw [ha',hb,hc,hd],
      .inr (by rw [ha',hB,neg_eq_zero.mp hE,hD])⟩

end Sextic
