import Uniform2754OrderedSurvivorBranch
import Uniform2754OrderedSurvivorCarry
import Uniform2754OrderedContinuingPacket
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

variable {H : Ticket → Prop} {i : ℕ}

theorem carryStarts (p : Fin 44) (g : ℕ) (k : Fin 3) (x y : Ticket) :
    (carry k x p g y).site (p.val+1) = (Event.path k x).site (p.val+1) := by
  have h := walking (j:=p.val) (g:=g) (k:=k) (x:=x) (Event.path k y) false
    (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (Nat.zero_le g)
  have start : (firstFrame k x p.val).atSite 0 ((carry k x p g y).site (p.val+1)) 1 := by
    simpa only [carry,Nat.add_zero,Geometry.size,pow_zero,Bool.toNat_false,Nat.cast_zero,sub_zero] using h
  exact samePoint start (Reentry.Partial.origin _ _)

theorem forced (ex : Exposed k (p.val+1+g) H) (hi : p.val+1+g ≤ 44) :
    Sparse (carry k x p g) blank (batchOf H) (p.val+1) (((batchOf H).card:ℚ) * 2^g) := by
  have u := switchAt (p:=p) (g:=g) (x:=x) (l:=0) ex (Subset.refl _)
    hi (by omega) (by omega) (fun a _ => carryStarts p g k x a)
  simpa using u

theorem splitCarry {V : Finset Ticket}
    (ex : Exposed k (p.val+1+g) H) (hi : p.val+1+g ≤ 44)
    (sub : V ⊆ batchOf H) (short : l ≤ 3) (top : p.val+1+l ≤ 44)
    (sel : ∀ a ∈ V, piece (carry k x p g a) (Event.path k x) (p.val+1) l i) :
    Sparse (carry k x p g) blank V (p.val+1+depth l i)
      (((batchOf H).card:ℚ)*2^g/2^depth l i) :=
  pieceSparse _ (forced (p:=p) (g:=g) (x:=x) ex hi) sub
    (fun a _ => carryStarts p g k x a) short top sel
#print axioms splitCarry
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
