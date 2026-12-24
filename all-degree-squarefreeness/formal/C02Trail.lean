import C01Early
import J03Assembly

namespace CubicHeat.Sieve

open CubicHeat.Orbit

set_option maxRecDepth 4096

lemma relax {n d : ℕ} (w : Trail n d) (b : d ≤ 3) : Trail n 3 := by
  cases w with
  | start pr big q a r => exact .start pr big q a (r.trans b)
  | advance t pr big l r => exact .advance t pr big l (r.trans b)

theorem trail_sound {a : Array ℕ} (v : Valid a 2) (n d k : ℕ)
    (w : Trail n d) (t : trail a n d k = true) : Trail n 3 := by
  induction k generalizing d with
  | zero => exact relax w (of_decide_eq_true t)
  | succ k ih =>
    rw [trail] at t
    split at t
    · exact relax w (by assumption)
    rename_i b
    let z := max 40 (d*(d-1)+2)
    let p := lower a n z d
    change (if z < p then trail a n (n%p) k else false) = true at t
    split at t
    · rename_i h
      have c : 40 < p ∧ d*(d-1)+2 < p := max_lt_iff.mp h
      exact ih _ (.advance w (lower_prime v n z d) c.1 c.2 le_rfl) t
    · contradiction

theorem initial_sound (ok : early = true) (n : ℕ)
    (l : 82 ≤ n) (r : n ≤ 720751) (e : n ∉ Cert.rescues) : Trail n 3 := by
  have absent : n ∉ exceptions := e
  have w := front_sound (a:=table 2 720750) absent 82 720670 ok l (by omega)
  have v := table_valid (lo:=2) (len:=720750) (by decide) (by decide)
  obtain ⟨p,hp,b,q,f,t⟩ := ready v w
  exact trail_sound v n (n%p) 120 (.start hp b q f le_rfl) t

end CubicHeat.Sieve
