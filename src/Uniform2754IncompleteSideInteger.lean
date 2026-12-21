import Uniform2754IncompleteSideCross
import Uniform2754IncompleteSideFraction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

def transitionOK (m t L c : ℕ) (p : ℚ) (y : ℤ) (u : Spot) (a value charge : ℕ) :=
  m ≤ u.1 → Cross p.num.toNat p.den (basic p u).num.toNat (basic p u).den
    (returnUnits y L (Secondary.height t L) c u a) value charge

theorem integerStep {m t L c : ℕ} {p : ℚ} {y : ℤ} {u : Spot} {a value charge : ℕ}
    {b : ℕ → Spot → ℚ} (hp : 0 < p) (age : u.1 < 11)
    (ha : a ≤ Secondary.height t L) (eq : b c u = stopRate u (Secondary.height t L) a)
    (ok : transitionOK m t L c p y u a value charge) :
    unitFee m p (scalarBonus L (Secondary.height t L) c b p y) u * value ≤ (charge:ℚ) := by
  rw [unitFee]
  split
  · rename_i eligible
    exact crossBound (numeratorPositive hp) (Nat.pos_of_ne_zero p.den_nz)
      (Nat.pos_of_ne_zero (basic p u).den_nz) (naturalRatio hp.le)
      (naturalRatio (basicNN hp.le u)) (returnUpper t L c y u age b a ha eq) (ok eligible)
  rw [zero_mul]
  exact Nat.cast_nonneg _

theorem integerEntry {m t L c scale v : ℕ} {p : ℚ} {g y : ℤ} {b : ℕ → Spot → ℚ}
    (hp : 0 < p) (nn : ∀ i z, 0 ≤ b i z) (pos : 0 < scale)
    (a : Spot → ℕ) (ha : ∀ u ∈ slotsHere 1 11, a u ≤ Secondary.height t L)
    (eq : ∀ u ∈ slotsHere 1 11, b c u = stopRate u (Secondary.height t L) (a u))
    (arc : ℤ → Spot → ℕ)
    (checked : ∀ r, 0 ≤ r → r < y → ∀ u ∈ outgoing intervals (slotsHere 1 11) g y r,
      transitionOK m t L c p y u (a u)
        (units intervals (slotsHere 1 11) g y scale arc (intervals.right u) (r+g+1)) (arc r u))
    (cap : units intervals (slotsHere 1 11) g y scale arc 0 0 ≤ v) :
    Entry m L (Secondary.height t L) c p b g y scale v := by
  refine ⟨arc,⟨pos,fun u _ => unitNN m hp.le
    (scalarBonusOne L (Secondary.height t L) c nn hp.le y) u,?_⟩,cap⟩
  intro r lo lt u hu
  have mem := (mem_filter.mp hu).1
  exact integerStep hp ((slotsMem u).mp mem).1 (ha u mem) (eq u mem) (checked r lo lt u hu)

#print axioms integerEntry
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
