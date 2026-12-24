import Init

namespace CubicHeat.Sieve

-- A one-sided filter. Only rejecting a genuine prime could hurt coverage.
def keep (p : Nat) : Nat → Bool
  | 0 => true
  | d+1 => if d+2 < p && p%(d+2) == 0 then false else keep p d

def divisors : List Nat :=
  (List.range 103601).filter (fun p => decide (2 ≤ p) && keep p 322)

def fill (lo : Nat) (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | d+1 => fill (lo+1) (a.push lo) d

def strip (p v : Nat) : Nat :=
  if _h : 1 < p ∧ p < v ∧ v%p = 0 then strip p (v/p) else v
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) _h.1

def mark (p i : Nat) (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | d+1 =>
    if h : i < a.size then mark p (i+p) (a.set i (strip p a[i])) d else a

def pass (lo : Nat) (a : Array Nat) (p : Nat) :=
  mark p ((p - lo%p)%p) a a.size

def table (lo len : Nat) : Array Nat :=
  divisors.foldl (pass lo) (fill lo (Array.emptyWithCapacity len) len)

def good (cut val n : Nat) : Bool :=
  if cut == 0 then val == n else decide (cut < val)

def scan (a : Array Nat) (lo start cut dist i untilN : Nat) : Nat → Bool
  | 0 => true
  | f+1 =>
    if h : i < a.size then
      let n := lo+i
      let next := if good cut a[i] n then n+dist else untilN
      if start ≤ n && next < n then false
      else scan a lo start cut dist (i+1) next f
    else false

def covers (a : Array Nat) (lo start cut dist : Nat) : Bool :=
  scan a lo start cut dist 0 0 a.size

def testBlock (mid : Bool) (lo len : Nat) : Bool :=
  let b := lo-400
  let a := table b (len+400)
  if mid then
    covers a b lo 0 281 && covers a b lo 100000 42 && covers a b lo 4096 15 &&
    covers a b lo 512 6 && covers a b lo 40 2
  else
    covers a b lo 0 381 && covers a b lo 145000 22 && covers a b lo 4096 9 &&
    covers a b lo 74 2

def run (mid : Bool) (lo step : Nat) : Nat → Bool
  | 0 => true
  | k+1 => testBlock mid lo step && run mid (lo+step) step k

def startN (mid : Bool) := if mid then 720752 else 1000000001
def endN (mid : Bool) := if mid then 1000000001 else 10726905041
def partLo (mid : Bool) (i : Nat) := startN mid + i*200000000
def partLen (mid : Bool) (i : Nat) := min 200000000 (endN mid - partLo mid i)

def region (mid : Bool) (lo len : Nat) : Bool :=
  run mid lo 200000 (len/200000) &&
    testBlock mid (lo+200000*(len/200000)) (len%200000)

def ticket (mid : Bool) (i : Nat) := region mid (partLo mid i) (partLen mid i)

def exceptions : List Nat := [92, 93, 100, 112, 116, 117, 121, 122, 123, 124, 125, 126, 145, 148, 154, 155, 156, 162, 170, 171, 176, 186, 187, 190, 209, 210, 222, 232, 261, 290, 306, 324, 325, 342, 343, 352, 392, 407, 408, 442, 495, 496, 529, 540, 552, 667, 704, 715, 784, 962, 1001, 1276, 1332, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1445, 1520, 1521, 1666, 1702, 2002, 2025, 2432, 2738, 3250, 3627, 5292, 7106, 9802, 13312, 13456, 17577]

def pick (a : Array Nat) (x : Nat) : Nat :=
  if h : x-2 < a.size then a[x-2] else 2

def nearest (a : Array Nat) (x : Nat) : Nat → Nat
  | 0 => 2
  | f+1 =>
    let p := pick a x
    if p == x then p else nearest a (x-1) f

def lower (a : Array Nat) (x threshold : Nat) : Nat → Nat
  | 0 => 2
  | f+1 =>
    let p := pick a x
    if threshold < p then p else lower a (x-1) threshold f

def trail (a : Array Nat) (n d : Nat) : Nat → Bool
  | 0 => decide (d ≤ 3)
  | k+1 =>
    if d ≤ 3 then true else
    let z := max 40 (d*(d-1)+2)
    let p := lower a n z d
    if z < p then trail a n (n%p) k else false

def one (a : Array Nat) (n : Nat) : Bool :=
  let p := nearest a n 120
  decide (41 ≤ p) && n/p == 1 && (12*(n%p)+1)%p != 0 && trail a n (n%p) 120

def front (a : Array Nat) (n : Nat) : Nat → Bool
  | 0 => true
  | f+1 => (one a n || exceptions.contains n) && front a (n+1) f

def early : Bool := front (table 2 720750) 82 720670

end CubicHeat.Sieve
