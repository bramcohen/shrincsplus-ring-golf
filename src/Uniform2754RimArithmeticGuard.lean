import Uniform2754RimArithmeticDefCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Guard ranks have third coordinate 22-i-j. Omit zero weights. -/
structure GuardRank where
  i : ℕ
  j : ℕ
  w : ℕ

def GuardRank.k (g : GuardRank) := 22 - (g.i + g.j)

def guardRanks : List GuardRank := [
  ⟨0,0,4⟩,
  ⟨0,1,3⟩,
  ⟨0,2,3⟩,
  ⟨0,3,3⟩,
  ⟨0,4,2⟩,
  ⟨0,5,2⟩,
  ⟨0,6,2⟩,
  ⟨0,7,2⟩,
  ⟨0,8,1⟩,
  ⟨1,0,3⟩,
  ⟨1,1,3⟩,
  ⟨1,2,3⟩,
  ⟨1,3,3⟩,
  ⟨1,4,3⟩,
  ⟨1,5,2⟩,
  ⟨1,6,2⟩,
  ⟨1,7,2⟩,
  ⟨1,8,2⟩,
  ⟨1,9,1⟩,
  ⟨2,0,3⟩,
  ⟨2,1,3⟩,
  ⟨2,2,3⟩,
  ⟨2,3,3⟩,
  ⟨2,4,3⟩,
  ⟨2,5,3⟩,
  ⟨2,6,2⟩,
  ⟨2,7,2⟩,
  ⟨2,8,2⟩,
  ⟨2,9,2⟩,
  ⟨2,10,1⟩,
  ⟨3,0,3⟩,
  ⟨3,1,3⟩,
  ⟨3,2,3⟩,
  ⟨3,3,3⟩,
  ⟨3,4,3⟩,
  ⟨3,5,2⟩,
  ⟨3,6,2⟩,
  ⟨3,7,2⟩,
  ⟨3,8,2⟩,
  ⟨3,9,2⟩,
  ⟨3,10,2⟩,
  ⟨3,11,1⟩,
  ⟨3,12,1⟩,
  ⟨4,0,2⟩,
  ⟨4,1,2⟩,
  ⟨4,2,2⟩,
  ⟨4,3,2⟩,
  ⟨4,4,2⟩,
  ⟨4,5,2⟩,
  ⟨4,6,2⟩,
  ⟨4,7,2⟩,
  ⟨4,8,2⟩,
  ⟨4,9,2⟩,
  ⟨4,10,2⟩,
  ⟨4,11,2⟩,
  ⟨4,12,2⟩,
  ⟨4,13,1⟩,
  ⟨5,0,1⟩,
  ⟨5,1,1⟩,
  ⟨5,2,2⟩,
  ⟨5,3,2⟩,
  ⟨5,4,2⟩,
  ⟨5,5,2⟩,
  ⟨5,6,2⟩,
  ⟨5,7,2⟩,
  ⟨5,8,2⟩,
  ⟨5,9,2⟩,
  ⟨5,10,2⟩,
  ⟨5,11,2⟩,
  ⟨5,12,2⟩,
  ⟨5,13,2⟩,
  ⟨6,2,1⟩,
  ⟨6,3,1⟩,
  ⟨6,4,2⟩,
  ⟨6,5,2⟩,
  ⟨6,6,2⟩,
  ⟨6,7,2⟩,
  ⟨6,8,2⟩,
  ⟨6,9,2⟩,
  ⟨6,10,2⟩,
  ⟨6,11,2⟩,
  ⟨6,12,2⟩,
  ⟨6,13,2⟩,
  ⟨7,4,1⟩,
  ⟨7,5,2⟩,
  ⟨7,6,2⟩,
  ⟨7,7,2⟩,
  ⟨7,8,2⟩,
  ⟨7,9,2⟩,
  ⟨7,10,2⟩,
  ⟨7,11,2⟩,
  ⟨7,12,2⟩,
  ⟨7,13,2⟩,
  ⟨8,5,1⟩,
  ⟨8,6,2⟩,
  ⟨8,7,2⟩,
  ⟨8,8,2⟩,
  ⟨8,9,2⟩,
  ⟨8,10,2⟩,
  ⟨8,11,2⟩,
  ⟨8,12,2⟩,
  ⟨8,13,3⟩,
  ⟨9,6,1⟩,
  ⟨9,7,2⟩,
  ⟨9,8,2⟩,
  ⟨9,9,2⟩,
  ⟨9,10,2⟩,
  ⟨9,11,3⟩,
  ⟨9,12,3⟩,
  ⟨9,13,1⟩,
  ⟨10,6,1⟩,
  ⟨10,7,1⟩,
  ⟨10,8,2⟩,
  ⟨10,9,2⟩,
  ⟨10,10,2⟩,
  ⟨10,11,3⟩,
  ⟨10,12,3⟩,
  ⟨11,7,1⟩,
  ⟨11,8,2⟩,
  ⟨11,9,2⟩,
  ⟨11,10,3⟩,
  ⟨11,11,3⟩]

def turns : List ℕ := [0,1]

/-- Ordered (midpoint, alternative midpoint) pairs. -/
def positions (cut : Cut) (u : ℕ) : List Cut :=
  [(1025,1026-2*u)] ++
  (if cut.1 = 0 then [((2048+u)%2049,(2049-u)%2049)] else []) ++
  (if cut.2 = 0 then [((2050+u)%2049,(2051-u)%2049)] else []) ++
  (if cut.1 < 2 then [(1024,1025-2*u)] else []) ++
  (if cut.2 < 2 then [(1026,1027-2*u)] else [])

def hits (g q : GuardRank) (A B v : ℕ) (p : Cut) : List Bool :=
  let leaf := (2*p.1+v)%2049
  let sib := (2*p.1+1-v)%2049
  let r := p.1 = 1-A ∨ (p.2 = 1-A ∧ q.i ≥ g.i)
  [decide (leaf = 2*A+1-B ∨ (sib = 2*A+1-B ∧ q.j ≥ g.j)),
   decide ((leaf = 2*A+B ∧ q.k ≥ g.k) ∨ (sib = 2*A+B ∧ q.j = 13 ∧ g.k = 0)),
   decide (r ∨ (2*(1-A)+4098-2*p.1)%2049 ≤ 1),
   decide (r ∨ (2*(1-A)+4099-2*p.1)%2049 ≤ 1)]

def avoid (g : GuardRank) (A B : ℕ) (ps : ℕ → List Cut) (mask : ℕ) : ℕ :=
  (guardRanks.map fun q => q.w * (turns.map fun u =>
    (turns.map fun v => ((ps u).filter fun p =>
      ((hits g q A B v p).zipIdx.all fun z => !(z.1 && mask.testBit z.2))).length).sum).sum).sum

/-- Signed sieve of the four guard tests. -/
def sieve (cut : Cut) (c h : ℕ) : ℤ :=
  (guardRanks.map fun g => (g.w : ℤ) * (turns.map fun A => (turns.map fun B =>
    ((List.range 16).map fun mask =>
      (-1 : ℤ)^(((List.range 4).filter mask.testBit).length) *
      (avoid g A B (fun u => [(u,1-u)]) mask : ℤ)^c *
      (avoid g A B (positions cut) mask : ℤ)^h).sum).sum).sum).sum

/-- One centered helper must tie all three ranks. The opposite final turn
is also possible at the exceptional rank with j=13 and k=0. -/
def singleCenter : ℕ :=
  (guardRanks.map fun g => 4 * g.w * g.w * (if g.j = 13 ∧ g.k = 0 then 2 else 1)).sum

def guards : Moments := fun cut c h =>
  (match c,h with
   | 0,0 | 0,1 => (0 : ℤ)
   | 1,0 => (singleCenter : ℤ)
   | c,h => sieve cut c h) * 1020^(78-c-h)

theorem rankSanity : (guardRanks.map GuardRank.w).sum = 255 ∧
    (guardRanks.all fun g => decide (g.i ≤ 11 ∧ g.j ≤ 13 ∧ g.i+g.j ≤ 22)) = true ∧
    (guardRanks.map fun g => (g.i,g.j)).Nodup := by decide +kernel

theorem singleCenter_eq : singleCenter = 2320 := by decide +kernel

theorem tiny_guards : Tiny guards (2320 * 1020^77) := by
  intro cut
  simp [guards,singleCenter_eq]

#print axioms tiny_guards
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
