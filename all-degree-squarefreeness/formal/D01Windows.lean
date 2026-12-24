import B02Block
import C02Trail

namespace CubicHeat.Sieve

open CubicHeat.Orbit

lemma close_mod {p x n d : ℕ} (v : p ∣ x) (l : x ≤ n) (h : n ≤ x+d) :
    n%p ≤ d := by
  have b : n%p = (n-x)%p := by
    calc
      _ = (n-x+x)%p := by rw [Nat.sub_add_cancel l]
      _ = (n-x)%p := by rw [← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd v,add_zero]
  rw [b]
  exact (Nat.mod_le _ _).trans (by omega)

theorem offset_of {n cut d : ℕ} (h : Witness cut d n) (z : 0 < cut) :
    Offset n cut d := by
  obtain ⟨p,x,pr,dv,a,l,b⟩ := h
  simp [z.ne'] at a
  exact ⟨p,pr,a,close_mod dv l b⟩

theorem window_of {n d : ℕ} (h : Witness 0 d n) (l : 720752 ≤ n) (u : d ≤ 381) :
    Window n d := by
  obtain ⟨p,x,pr,dv,a,b,c⟩ := h
  simp at a
  refine ⟨p,pr,?_,close_mod dv b c⟩
  apply (Nat.div_eq_of_lt_le ?_ ?_)
  all_goals omega

theorem middle_sound (a : AllJobs) (n : ℕ) (l : 720752 ≤ n) (r : n ≤ 1000000000) :
    Middle n := by
  have w := jobs_sound a (mid:=true) (n:=n) l (show n < 1000000001 by omega)
  simp only [Need, ↓reduceIte] at w
  exact ⟨window_of w.1 l (by decide),offset_of w.2.1 (by decide),
    offset_of w.2.2.1 (by decide),offset_of w.2.2.2.1 (by decide),
    offset_of w.2.2.2.2 (by decide)⟩

theorem last_sound (a : AllJobs) (n : ℕ) (l : 1000000001 ≤ n) (r : n ≤ 10726905040) :
    Last n := by
  have w := jobs_sound a (mid:=false) (n:=n) l (show n < 10726905041 by omega)
  simp only [Need, Bool.false_eq_true, ↓reduceIte] at w
  exact ⟨window_of w.1 (by omega) (by decide),offset_of w.2.1 (by decide),
    offset_of w.2.2.1 (by decide),offset_of w.2.2.2 (by decide)⟩

theorem discharge (a : early = true) (h : AllJobs) : Cert.PrimeInputs :=
  ⟨initial_sound a, middle_sound h, last_sound h⟩

theorem checked (a : early = true) (h : AllJobs) (n : ℕ) :
    Squarefree (CubicAppell.Census.heatD n) :=
  Cert.allHeatOfPrimes (discharge a h) n

end CubicHeat.Sieve
