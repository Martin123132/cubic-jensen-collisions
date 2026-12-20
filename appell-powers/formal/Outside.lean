import Events
import Far

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open Split
def leftRoots (m : ℕ) (t l : ℝ) : Finset ℝ := region (2*t) 1 m (Set.Iic l)

theorem root_mem (t x : ℝ) (m : ℕ) :
    x ∈ rootsR (2*t) 1 m ↔ cubic t m x = 0 := by rw [in_roots,heat_zero]

theorem left_mem (t x l : ℝ) (m : ℕ) :
    x ∈ leftRoots m t l ↔ cubic t m x = 0 ∧ x ≤ l := by
  rw [leftRoots,in_region,heat_zero]
  rfl

theorem near_regular {t : ℝ} {n : ℕ} (ht : t ∉ events (n+2)) :
    ∀ᶠ u in 𝓝 t, count (n+2) u = count (n+2) t := by
  apply stable_all (c := fun t => 2*t) (d := fun _ => 1) (by fun_prop) continuous_const
  exact fun x h hd => ht ((real_criterion _ _).mpr ⟨x,h,hd⟩)

/-- The cutoff lies strictly inside the A6 disk. This makes its boundary
    root-free at the event, even if a different root sits on the disk rim. -/
theorem central {q a r : ℝ} {n : ℕ} (hr : 0 < r)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0)
    (hb : ∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) :
    count (n+2) q = (leftRoots (n+2) q (a-r/2)).card + 1 ∧
    ∀ᶠ t in 𝓝 q, (leftRoots (n+2) t (a-r/2)).card =
      (leftRoots (n+2) q (a-r/2)).card := by
  have h : ∀ x : ℝ, cubic q (n+2) x = 0 → x ≠ a →
      deriv (cubic q (n+2)) x ≠ 0 ∧ x < a-r/2 := by
    intro x hx hn
    have ne := Complex.ofReal_injective.ne hn
    obtain ⟨h1,h2⟩ := (collision_location q n a hz hd).2.2 x hx ne
    refine ⟨h1,?_⟩
    have hlt : x < a := h2 rfl
    by_contra! hh
    apply ne
    apply (hb _ _).mp hx
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    constructor <;> linarith
  constructor
  · have e : rootsR (2*q) 1 (n+2) = insert a (leftRoots (n+2) q (a-r/2)) := by
      ext x
      rw [root_mem,Finset.mem_insert,left_mem]
      by_cases he : x = a
      · simp [he,hz]
      · exact ⟨fun hx => Or.inr ⟨hx,(h x hx he).2.le⟩,fun hu => (hu.resolve_left he).1⟩
    have ha : a ∉ leftRoots (n+2) q (a-r/2) := by
      rw [left_mem]
      rintro ⟨_,h'⟩
      linarith
    rw [count,e,Finset.card_insert_of_notMem ha]
  · apply stable (c := fun t => 2*t) (d := fun _ => 1) (by fun_prop) continuous_const
      _ _ _ isClosed_Iic
    intro x hx he
    have hn : x ≠ a := by
      have : x ≤ a-r/2 := hx
      linarith
    obtain ⟨h1,h2⟩ := h x ((heat_zero _ _ _).mpr he) hn
    exact ⟨fun h' => h1 ((heat_deriv _ _ _).mpr h'),Iic_mem_nhds h2⟩

#print axioms near_regular
#print axioms central
end CubicAppell.Census
