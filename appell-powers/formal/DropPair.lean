import Outside

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open Split

theorem add_pair {m : ℕ} {q a r h : ℝ} {b : ℂ → ℂ}
    (hr : 0 < r) (ht : Top m q a r b h) (hb : a-r/2 < (b (-step h)).re) :
    count m (q-h) = (leftRoots m (q-h) (a-r/2)).card + 2 ∧
    count m (q+h) = (leftRoots m (q+h) (a-r/2)).card := by
  obtain ⟨⟨hp,hs,_,_⟩,_,hlo,hhi⟩ := ht
  let x := (b (step h)).re
  let y := (b (-step h)).re
  have ex : (x:ℂ) = b (step h) := Complex.ext rfl hs.1.symm
  have ey : (y:ℂ) = b (-step h) := Complex.ext rfl hs.2.1.symm
  have hy : a-r/2 < y := hb
  have hyx : y < x := hs.2.2.1.trans hs.2.2.2
  have hx := hy.trans hyx
  have zx : cubic (q-h:ℝ) m x = 0 := by
    rw [ex]; exact (hp.2.2.2.2 _ hp.1).mpr (Or.inl rfl)
  have zy : cubic (q-h:ℝ) m y = 0 := by
    rw [ey]; exact (hp.2.2.2.2 _ hp.2.1).mpr (Or.inr rfl)
  constructor
  · let L := leftRoots m (q-h) (a-r/2)
    have e : rootsR (2*(q-h)) 1 m = insert x (insert y L) := by
      ext z
      rw [root_mem,Finset.mem_insert,Finset.mem_insert,left_mem]
      constructor
      · intro hz
        rcases hlo z hz with hu|hu|hu
        · exact Or.inl (Complex.ofReal_injective (hu.trans ex.symm))
        · exact Or.inr (Or.inl (Complex.ofReal_injective (hu.trans ey.symm)))
        · exact Or.inr (Or.inr ⟨hz,by linarith⟩)
      · rintro (rfl|rfl|⟨hz,_⟩)
        · exact zx
        · exact zy
        · exact hz
    have hxl : x ∉ insert y L := by
      rw [Finset.mem_insert,left_mem]
      exact fun hu => hx.not_ge (hu.resolve_left hyx.ne').2
    have hyl : y ∉ L := fun hu => hy.not_ge ((left_mem _ _ _ _).mp hu).2
    rw [count,e,Finset.card_insert_of_notMem hxl,Finset.card_insert_of_notMem hyl]
  · have e : rootsR (2*(q+h)) 1 m = leftRoots m (q+h) (a-r/2) := by
      ext z
      rw [root_mem,left_mem]
      exact ⟨fun hz => ⟨hz,by linarith [hhi z hz]⟩,And.left⟩
    rw [count,e]

theorem event_sides {q : ℝ} {n : ℕ} (he : q ∈ events (n+2)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), count (n+2) (q-h) = count (n+2) q + 1 ∧
      count (n+2) (q+h) + 1 = count (n+2) q := by
  obtain ⟨a,r,δ,b,hr,hδ,hz,hd,_,hball,h0,h1,ht,_,_⟩ :=
    rightmost_split q n ((in_events _ _).mp he)
  obtain ⟨hs,hleft⟩ := central hr hz hd hball
  have hminus : Tendsto (fun h : ℝ => q-h) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun h : ℝ => q-h) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hplus : Tendsto (fun h : ℝ => q+h) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun h : ℝ => q+h) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hsmall : Tendsto (fun h => -step h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (real_step.mono_right nhdsWithin_le_nhds).neg
  have hnear : Tendsto (fun h => (b (-step h)).re) (𝓝[>] 0) (𝓝 a) := by
    simpa only [Function.comp_def,h0,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (h1.continuousAt.tendsto.comp hsmall)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    hminus.eventually hleft,hplus.eventually hleft,
    hnear.eventually (Ioi_mem_nhds (by linarith : a-r/2 < a))]
    with h hp hh hm hu hn
  obtain ⟨e1,e2⟩ := add_pair hr (ht h hp hh) hn
  rw [e1,e2,hm,hu,hs]
  omega

#print axioms add_pair
#print axioms event_sides
end CubicAppell.Census
