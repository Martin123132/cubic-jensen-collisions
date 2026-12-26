import Discs

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev Pair := ℂ × ℂ

def bag (p : Pair) : Multiset ℂ := {p.1,p.2}
def centre (p : Pair) := (p.1+p.2)/2
def gap (p : Pair) := (p.1-p.2)/2

def Fits (a : ℂ) (r : ℝ) (S : Multiset ℂ) (p : Pair) := disc a r S = bag p

def Tracks (e : ℝ) (p q : Pair) :=
    dist p.1 q.1 ≤ e ∧ dist p.2 q.2 ≤ e

variable {p q : Pair} {a : ℂ} {r e : ℝ} {S T : Multiset ℂ}

theorem bag_order (p : Pair) (x y : ℂ) (h : bag p = {x,y}) :
    p = (x,y) ∨ p = (y,x) := by
  rcases p with ⟨u,v⟩
  change ({u,v} : Multiset ℂ) = {x,y} at h
  have hu : u = x ∨ u = y := by
    have : u ∈ ({x,y} : Multiset ℂ) := by rw [← h]; simp
    simpa using this
  rcases hu with rfl | rfl
  · left
    have : ({v} : Multiset ℂ) = {y} := (Multiset.cons_inj_right u).mp h
    simpa using this
  · right
    rw [Multiset.pair_comm x u] at h
    have : ({v} : Multiset ℂ) = {x} := (Multiset.cons_inj_right u).mp h
    simpa using this

theorem Matched.order (h : Matched e (bag p) (bag q)) :
    Tracks e p q ∨ Tracks e p q.swap := by
  obtain ⟨m,hp,hq,cost⟩ := h
  have hc : m.card = 2 := by
    rw [← Multiset.card_map Prod.fst m,hp,bag,Multiset.card_pair]
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hc
  have hx := cost x (by simp)
  have hy := cost y (by simp)
  have ap := bag_order p x.1 y.1 (by rw [← hp]; simp)
  have aq := bag_order q x.2 y.2 (by rw [← hq]; simp)
  rcases ap with rfl|rfl <;> rcases aq with rfl|rfl
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hx,hy⟩
  · exact .inr ⟨hy,hx⟩
  · exact .inl ⟨hy,hx⟩

theorem Secure.labels (h : Secure a r S) : ∃ p : Pair, Fits a r S p := by
  obtain ⟨u,v,he⟩ := Multiset.card_eq_two.mp h.two
  exact ⟨(u,v),he⟩

theorem Fits.inside (hp : Fits a r S p) : dist p.1 a < r ∧ dist p.2 a < r := by
  unfold Fits at hp
  have h₁ : p.1 ∈ disc a r S := by rw [hp]; simp [bag]
  have h₂ : p.2 ∈ disc a r S := by rw [hp]; simp [bag]
  exact ⟨(Multiset.mem_filter.mp h₁).2,(Multiset.mem_filter.mp h₂).2⟩

theorem local_order (hs : Secure a r S) (ht : Secure a r T)
    (hp : Fits a r S p) (hq : Fits a r T q) (h : Matched e S T) :
    Tracks e p q ∨ Tracks e p q.swap := by
  by_cases he : e < 2*r
  · apply Matched.order
    rw [← show disc a r S = bag p from hp,← show disc a r T = bag q from hq]
    exact hs.part ht h he
  left
  have ha := hp.inside
  have hb := hq.inside
  rw [dist_comm q.1,dist_comm q.2] at hb
  exact ⟨by linarith [dist_triangle p.1 a q.1],by linarith [dist_triangle p.2 a q.2]⟩

theorem Tracks.estimates (h : Tracks e p q) :
    dist (centre p) (centre q) ≤ e ∧ dist (gap p) (gap q) ≤ e := by
  rcases h with ⟨h₁,h₂⟩
  rw [Complex.dist_eq] at h₁ h₂
  constructor
  · rw [Complex.dist_eq,show centre p - centre q =
        ((p.1-q.1)+(p.2-q.2))/2 by unfold centre; ring,norm_div,Complex.norm_ofNat]
    linarith [norm_add_le (p.1-q.1) (p.2-q.2)]
  · rw [Complex.dist_eq,show gap p - gap q =
        ((p.1-q.1)-(p.2-q.2))/2 by unfold gap; ring,norm_div,Complex.norm_ofNat]
    linarith [norm_sub_le (p.1-q.1) (p.2-q.2)]

def orient (s : Bool) (z : ℂ) : ℂ := if s then -z else z

theorem matched_gap (hs : Secure a r S) (ht : Secure a r T)
    (hp : Fits a r S p) (hq : Fits a r T q) (h : Matched e S T) :
    dist (centre p) (centre q) ≤ e ∧ ∃ s : Bool, dist (gap p) (orient s (gap q)) ≤ e := by
  rcases local_order hs ht hp hq h with h|h
  · exact ⟨h.estimates.1,false,h.estimates.2⟩
  obtain ⟨hs,hg⟩ := h.estimates
  rw [show centre q.swap = centre q by simp [centre,add_comm]] at hs
  rw [show gap q.swap = -gap q by simp [gap]; ring] at hg
  exact ⟨hs,true,hg⟩

end Timing
