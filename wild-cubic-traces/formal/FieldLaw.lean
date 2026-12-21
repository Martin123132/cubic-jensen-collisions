import Bridge

noncomputable section
namespace WildTrace
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "R" => ZMod (p^s)

/-- The graph of the reduction of the ordinary field trace of the cube.
The input presentation and its kernel are certified by field_bridge. -/
def graph (t s : ℕ) (a : ℤ_[p]ˣ) (z : fiber t s a) (u : ZMod (p^s)) : Prop :=
  ∃ (x : whole t a) (c : Z), reduce t s a x = z ∧
    algebraMap Z K c = Algebra.trace K (extension t a) (embed t a x ^ 3) ∧
    PadicInt.toZModPow s c = u

theorem graph_iff (ht : 0 < t) (hs : 0 < s) (a : ℤ_[p]ˣ) (z : fiber t s a) (u : R) :
    graph t s a z u ↔ Algebra.trace R (fiber t s a) (z^3) = u := by
  obtain ⟨_,_,_,onto,_,specialize⟩ := field_bridge a ht hs
  constructor
  · rintro ⟨x,c,rfl,hc,rfl⟩
    obtain ⟨d,hd,h⟩ := specialize x
    rw [← h, IsFractionRing.injective Z K (hd.trans hc.symm)]
  · intro h
    obtain ⟨x,hx⟩ := onto z
    obtain ⟨c,hc,hr⟩ := specialize x
    exact ⟨x,c,hx,hc,by rw [hr,hx,h]⟩

def same (t s : ℕ) (a b : ℤ_[p]ˣ) : Prop :=
  ∃ F : fiber t s a ≃ₗ[ZMod (p^s)] fiber t s b, ∀ z u,
    graph t s a z u ↔ graph t s b (F z) u

theorem same_iff (ht : 0 < t) (hs : 0 < s) (a b : ℤ_[p]ˣ) :
    same t s a b ↔ (orbits p t s).r a b := by
  constructor
  · rintro ⟨F,h⟩
    refine ⟨F,fun z => ?_⟩
    exact (graph_iff ht hs _ _ _).mp ((h z _).mp ((graph_iff ht hs _ _ _).mpr rfl))
  · rintro ⟨F,h⟩
    exact ⟨F,fun z u => by rw [graph_iff ht hs, graph_iff ht hs, h]⟩

theorem field_law (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) (a b : ℤ_[p]ˣ) :
    same t s a b ↔ criterion t s (label a : ZMod p) (label b : ZMod p) :=
  (same_iff ht hs a b).trans (law hp ht hs a b)

theorem field_vanishes (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) (a : ℤ_[p]ˣ) :
    (∀ z, graph t s a z 0) ↔ s ≤ t := by
  simp only [graph_iff ht hs]
  exact finite_vanishes_iff hp ht hs (a.isUnit.map (PadicInt.toZModPow s))

theorem pairwise (hp : 3 < p) (ht : 0 < t) (hs : 0 < s) {a b : ℤ_[p]ˣ}
    (hne : label a ≠ label b) :
    ¬same t s a b ↔
      (if label a / label b ∈ cubes p then 2*t+2 else t+2) ≤ s := by
  have hc := cube_class (label a) (label b)
  change _ ↔ (↑(label a) : (ZMod p)ˣ ⧸ cubes p) = ↑(label b) at hc
  rw [QuotientGroup.eq_iff_div_mem] at hc
  have h : (label a : ZMod p) ≠ (label b : ZMod p) := fun H => hne (Units.ext H)
  rw [field_law hp ht hs, criterion,hc]
  by_cases H : label a / label b ∈ cubes p
  · simp [H,h]
    omega
  · simp [H,h]
    omega

theorem degree49 : (List.range 6).map (fun i => number 7 2 (i+1)) = [1,1,1,3,3,6] := by
  decide

end WildTrace
