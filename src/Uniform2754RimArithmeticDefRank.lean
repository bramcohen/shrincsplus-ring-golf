import Uniform2754RimArithmeticDefCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- Lexicographic order on four ranks in [0,7] summing to twelve. -/
def rawWords : List Word :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      (List.range 8).filterMap fun k =>
        if 5 ≤ i+j+k ∧ i+j+k ≤ 12 then some [i,j,k,12-(i+j+k)] else none

def weight (i : ℕ) := (i+1)*2025/315 - i*2025/315

def words : List (Word × ℕ) := rawWords.zipIdx.map fun z => (z.1,weight z.2)

def clears : ℕ → Pattern → Word → Word → Bool
  | _, [], _, _ => true
  | i, s::p, t, v =>
    (!s.1 || decide (v[i]?.getD 0 < t[i]?.getD 0)) && clears (i+1) p t v

def lose (i : ℕ) (p : Pattern) (t : Word) : ℕ :=
  (words.map fun v => if clears i p t v.1 then v.2 else 0).sum

/-- Count suffix directions exiting quietly before the end, for fixed
target and helper words. A selected slot forbids departure. -/
def depart : ℕ → Pattern → Word → Word → ℕ
  | _, [], _, _ => 0
  | i, s::p, t, v =>
    if s.1 && decide (t[i]?.getD 0 ≤ v[i]?.getD 0) then 0
    else (if s.1 then 0 else 2^p.length) + depart (i+1) p t v

def exits (i : ℕ) (p : Pattern) (t : Word) : ℕ :=
  (words.map fun v => depart i p t v.1 * v.2).sum

def a (p : Pattern) (t : Word) := exits 0 p t
def b (p : Pattern) (t : Word) := lose 0 p t

/-- Primary aliases consume a fair direction. All continuation direction
counts starting after slot i carry a factor 2^(i+1) before this division. -/
def x : ℕ → Pattern → Word → ℕ
  | _, [], _ => 0
  | i, s::p, t =>
    (if s.2.1 then 8 * lose i [s] t + (if s.1 then 0 else 16200) else 0) +
    (if s.2.2 then 16200 + 2^i * exits (i+1) p t else 0) +
    x (i+1) p t

def y : ℕ → Pattern → Word → ℕ
  | _, [], _ => 0
  | i, s::p, t =>
    (if s.2.2 then 2^i * lose (i+1) p t else 0) + y (i+1) p t

/-- A direct binomial coefficient formula for [z^i](a+bz)^c(x+yz)^f. -/
def coeff (p : Pattern) (t : Word) (c f i : ℕ) : ℕ :=
  ((List.range (i+1)).map fun k =>
    (c.choose k * a p t ^ (c-k) * b p t ^ k) *
    (f.choose (i-k) * x 0 p t ^ (f-(i-k)) * y 0 p t ^ (i-k))).sum

def kernel (p : Pattern) (c f i : ℕ) : ℕ :=
  32400^(78-c-f) * (words.map fun z => z.2 * coeff p z.1 c f i).sum

theorem rankTotals : rawWords.length = 315 ∧ (words.map Prod.snd).sum = 2025 := by
  decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
