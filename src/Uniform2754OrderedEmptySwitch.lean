import Uniform2754OrderedPatchedApply
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional


theorem emptySwitch (p : Fin 44) (B : ℕ) (z : Core k) (s : Ranks (Fin n)) (x : Ticket)
    (U : Fin n → Finset (Core k)) (a : Fin n) (g : ℕ)
    (empty : ¬(Fintype.piFinset (tickets U)).Nonempty) :
    switched p B z s x U a g = 0 := by
  have old : (Fintype.piFinset (tickets U)).card = 0 :=
    card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp empty)
  have add := padded (tickets U) a
  rw [old,Nat.cast_zero,zero_mul] at add
  have zero (d) (y) : alternate p B U a g d y=0 := by
    unfold alternate
    split
    · rw [continuation,mean,add,div_zero]
    rw [original,mean,old,Nat.cast_zero,div_zero]
  simp only [switched,zero,zero_div,sum_const_zero,avgConst]
#print axioms emptySwitch
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
