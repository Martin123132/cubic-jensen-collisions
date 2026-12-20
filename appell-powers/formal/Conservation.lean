import DropPair

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem no_neighbours (S : Finset ℝ) (x : ℝ) :
    (∀ᶠ t in 𝓝[<] x, t ∉ S) ∧ (∀ᶠ t in 𝓝[>] x, t ∉ S) := by
  have h : ∀ᶠ t in 𝓝 x, ∀ y ∈ S, y ≠ x → t ≠ y := by
    rw [eventually_all_finset]
    intro y _
    by_cases he : y = x
    · simp [he]
    · exact (eventually_ne_nhds (Ne.symm he)).mono fun t ht _ => ht
  constructor
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
    exact fun he => ht t he (ne_of_lt hlt) rfl
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
    exact fun he => ht t he (ne_of_gt hlt) rfl

theorem adjacent {n : ℕ} {q : ℝ} (he : q ∈ events (n+2)) :
    (∀ᶠ t in 𝓝[<] q, count (n+2) t = count (n+2) q + 1) ∧
    (∀ᶠ t in 𝓝[>] q, count (n+2) t + 1 = count (n+2) q) := by
  have hm : Tendsto (fun t => q-t) (𝓝[<] q) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun t => q-t) := by fun_prop
    refine ⟨?_,?_⟩
    · simpa using (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < q from ht)
  have hp : Tendsto (fun t => t-q) (𝓝[>] q) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun t => t-q) := by fun_prop
    refine ⟨?_,?_⟩
    · simpa using (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := Set.Ioi q))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show q < t from ht)
  constructor
  · filter_upwards [hm.eventually (event_sides he)] with t ht
    simpa only [sub_sub_cancel] using ht.1
  · filter_upwards [hp.eventually (event_sides he)] with t ht
    simpa only [add_sub_cancel] using ht.2

def score (m : ℕ) (q : ℝ) : ℤ :=
  count m q + (if q ∈ events m then 1 else 0) + 2*cut (events m) q

theorem score_flat (n : ℕ) (q : ℝ) : Jump (score (n+2)) q 0 := by
  obtain ⟨hl,hr⟩ := no_neighbours (events (n+2)) q
  obtain ⟨hc,hd⟩ := cut_jump (events (n+2)) q
  by_cases he : q ∈ events (n+2)
  · obtain ⟨h1,h2⟩ := adjacent he
    constructor
    · filter_upwards [hl,hc,h1] with t ht hcut h
      simp only [score,ht,he,↓reduceIte,hcut,h,Nat.cast_add,Nat.cast_one]; ring
    · filter_upwards [hr,hd,h2] with t ht hcut h
      simp only [score,ht,he,↓reduceIte,hcut,← h,Nat.cast_add,Nat.cast_one]; ring
  · have hs := near_regular he
    constructor
    · filter_upwards [hl,hc,hs.filter_mono nhdsWithin_le_nhds] with t ht hcut h
      simp [score,ht,he,hcut,h]
    · filter_upwards [hr,hd,hs.filter_mono nhdsWithin_le_nhds] with t ht hcut h
      simp [score,ht,he,hcut,h]

theorem conservation (n : ℕ) (q : ℝ) : score (n+2) q = n+2 := by
  obtain ⟨u,hu,hn,hcut⟩ := (far_ends (n+2) (events (n+2))).1
  have e := flat isPreconnected_univ (fun x _ => score_flat n x) (Set.mem_univ q) (Set.mem_univ u)
  rw [e]
  simp [score,hu,hn,hcut]

theorem total (n : ℕ) : (events (n+2)).card = (n+2)/2 := by
  obtain ⟨u,hu,hn,hcut⟩ := (far_ends (n+2) (events (n+2))).2
  have h := conservation n u
  simp only [score,hu,hn,↓reduceIte,hcut] at h
  omega

theorem negative (n : ℕ) : ((events (n+2)).filter (· < 0)).card = (n+2)/3 := by
  have h := conservation n 0
  rw [score,count,mul_zero,cold_card,cut,Finset.sum_boole] at h
  simp only [origin_event] at h
  split_ifs at h <;> omega

#print axioms score_flat
#print axioms conservation
#print axioms total
#print axioms negative
end CubicAppell.Census
