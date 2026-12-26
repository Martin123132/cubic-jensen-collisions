import SecantLaw
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000


def W : ℂ[X] := -4031078400000*X^5 + 1679616000000*X^4 - 326592000000*X^3 + 37584000000*X^2 - 2592000000*X + 86400000

theorem valueW (z : ℂ) : W.eval z = -4031078400000*z^5 + 1679616000000*z^4 - 326592000000*z^3 + 37584000000*z^2 - 2592000000*z + 86400000 := by
  simp [W]

theorem degreeW : W.natDegree = 5 := by
  unfold W
  compute_degree!

theorem slopeW (z : ℂ) : (derivative W).eval z = -20155392000000*z^4 + 6718464000000*z^3 - 979776000000*z^2 + 75168000000*z - 2592000000 := by
  simp [W,derivative_mul,derivative_pow]
  ring

theorem nzW {z : ℂ} (e : W.eval z = 0) : z ≠ 0 := by
  rintro rfl
  norm_num [valueW] at e

def A : ℂ[X] := 86400000*X^10 - 432000000*X^9 + 972000000*X^8 - 1296000000*X^7 + 1133910000*X^6 - 678330000*X^5 + 278662000*X^4 - 76349000*X^3 + 12964900*X^2 - 1162900*X + 38569

theorem valueA (z : ℂ) : A.eval z = 86400000*z^10 - 432000000*z^9 + 972000000*z^8 - 1296000000*z^7 + 1133910000*z^6 - 678330000*z^5 + 278662000*z^4 - 76349000*z^3 + 12964900*z^2 - 1162900*z + 38569 := by
  simp [A]

theorem degreeA : A.natDegree = 10 := by
  unfold A
  compute_degree!

theorem slopeA (z : ℂ) : (derivative A).eval z = 864000000*z^9 - 3888000000*z^8 + 7776000000*z^7 - 9072000000*z^6 + 6803460000*z^5 - 3391650000*z^4 + 1114648000*z^3 - 229047000*z^2 + 25929800*z - 1162900 := by
  simp [A,derivative_mul,derivative_pow]
  ring

theorem nzA {z : ℂ} (e : A.eval z = 0) : z ≠ 0 := by
  rintro rfl
  norm_num [valueA] at e

def B : ℂ[X] := -3600000*X^7 + 10800000*X^6 - 12690000*X^5 + 6320000*X^4 - 826000*X^3 - 130500*X^2

theorem valueB (z : ℂ) : B.eval z = -3600000*z^7 + 10800000*z^6 - 12690000*z^5 + 6320000*z^4 - 826000*z^3 - 130500*z^2 := by
  simp [B]

theorem simpleW {z : ℂ} (e : W.eval z = 0) : (derivative W).eval z ≠ 0 := by
  intro h
  have id : (388800*z^3 - 51840*z^2 + 5940*z - 190) * W.eval z +
      (-77760*z^4 + 16848*z^3 - 2412*z^2 + 185*z - 7) * (derivative W).eval z = 1728000000 := by
    rw [valueW,slopeW]
    ring
  rw [e,h] at id
  norm_num at id

theorem simpleA {z : ℂ} (e : A.eval z = 0) : (derivative A).eval z ≠ 0 := by
  intro h
  have id : (-891086270400000000*z^8 + 3686737431600000000*z^7 - 6898855872960000000*z^6 + 7934213377806480000*z^5 - 6210559448773200000*z^4 + 3341664763334808000*z^3 - 1175855792093587000*z^2 + 240713046520123400*z - 18998012155313450) * A.eval z +
      (89108627040000000*z^9 - 413228056680000000*z^8 + 874222458876000000*z^7 - 1138364131428648000*z^6 + 1017729485173044000*z^5 - 643668312739390800*z^4 + 282571862079429100*z^3 - 81008167059800170*z^2 + 12787293739010870*z - 636584390838067) * (derivative A).eval z = 7549657287303661250 := by
    rw [valueA,slopeA]
    ring
  rw [e,h] at id
  norm_num at id

theorem separateB {z : ℂ} (e : A.eval z = 0) : B.eval z ≠ 0 := by
  intro h
  have id : (568073770677849295466554349520000*z^6 - 2430847267524466740537634141020000*z^5 + 3916073044621108753365437271882000*z^4 - 2793468293587041947001268201613500*z^3 + 623787017843344733332395241270500*z^2 + 118276374104030087489864885271000*z + 3922780525254395429010747923310) * A.eval z +
      (13633770496268383091197304388480000*z^9 - 85607875413123967955297828161440000*z^8 + 234184676018143974458892283364256000*z^7 - 369550693652666529376911175745544000*z^6 + 373990219834474191563925363357994800*z^5 - 253824871950851449345248783901299300*z^4 + 116255945901306211797532487952958160*z^3 - 34705073478124804111893899794715880*z^2 + 6108743721932240071564610448521333*z - 479894994042190915130155381380553) * B.eval z = 151297722078536777301515536654143390 := by
    rw [valueA,valueB]
    ring
  rw [e,h] at id
  norm_num at id

/-- Count the geometric labels, not just the mass of the time polynomial. -/
theorem label_count (p : ℂ[X]) {n : ℕ} (deg : p.natDegree = n)
    (simple : ∀ {z}, p.eval z = 0 → (derivative p).eval z ≠ 0) :
    p.roots.toFinset.card = n := by
  have hn : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! gt
    have m : z ∈ p.roots := Multiset.count_pos.mp (by rw [count_roots]; omega)
    apply simple (isRoot_of_mem_roots m)
    have he := isRoot_iterate_derivative_of_lt_rootMultiplicity gt
    rwa [Function.iterate_one, IsRoot.def] at he
  rw [Multiset.toFinset_card_of_nodup hn, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, deg]

theorem five_outer : W.roots.toFinset.card = 5 := label_count W degreeW simpleW

theorem ten_inner : A.roots.toFinset.card = 10 := label_count A degreeA simpleA

end Positions
