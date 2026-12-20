import PowerLimit

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

def Incoming (m : ℕ) (l t A R ε u : ℝ) : Prop :=
  ∃ x y : ℂ, Before m l t A R u x y ∧ Precise m t A ε u x y

def Outgoing (m : ℕ) (l t A R ε u : ℝ) : Prop :=
  ∃ x y : ℂ, After m l t A R u x y ∧ Precise m t A ε u x y

variable {n : ℕ} {l a r A R ε : ℝ}

theorem incoming {t s : ℝ} {x y : ℂ}
    (hr : Ready (n+1) l t a r A R s)
    (hp : Split.PairAt (n+1) a r s x y) (ho : Split.OffLine x y)
    (hc : ∀ w : ℝ, cubic s (n+1) w = 0 → w ≤ a-r)
    (hg : Precise (n+1) t A (min ε R) (time (n+1) l s)
      ((stretch (n+1) l s:ℂ)*x) ((stretch (n+1) l s:ℂ)*y)) :
    Incoming (n+1) l t A R ε (time (n+1) l s) := by
  obtain ⟨hn,hs,he,hf⟩ := hr
  obtain ⟨hx,hy,hg⟩ := hg
  have hw := window hp hn hf (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2
  exact ⟨_,_,before (by omega) hn hs he ho hc hw,
    (lt_min_iff.mp hx).1,(lt_min_iff.mp hy).1,(lt_min_iff.mp hg).1⟩

theorem outgoing {t s : ℝ} {x y : ℂ}
    (hr : Ready (n+1) l t a r A R s)
    (hp : Split.PairAt (n+1) a r s x y) (ho : Split.Straddles a x y)
    (hd : a-r < y.re)
    (hc : ∀ w : ℝ, cubic s (n+1) w = 0 → (w:ℂ) = x ∨ (w:ℂ) = y ∨ w ≤ a-r)
    (hg : Precise (n+1) t A (min ε R) (time (n+1) l s)
      ((stretch (n+1) l s:ℂ)*x) ((stretch (n+1) l s:ℂ)*y)) :
    Outgoing (n+1) l t A R ε (time (n+1) l s) := by
  obtain ⟨hn,hs,_,hf⟩ := hr
  obtain ⟨hx,hy,hg⟩ := hg
  have hw := window hp hn hf (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2
  exact ⟨_,_,after (by omega) hn hs ho hd hc hw,
    (lt_min_iff.mp hx).1,(lt_min_iff.mp hy).1,(lt_min_iff.mp hg).1⟩

#print axioms incoming
#print axioms outgoing
end CubicAppell.Transfer
