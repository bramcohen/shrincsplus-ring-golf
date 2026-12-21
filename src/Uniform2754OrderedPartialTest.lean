import Uniform2754OrderedPartialRank
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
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

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}

variable {t : ℕ} {w : Path} {a : I → Path}
    {b : PhysicalRanks.Column} {c : I → PhysicalRanks.Column}

omit [Fintype I] [DecidableEq I] in
theorem beforeBoundary (q r : Ranks I) (ht : t < 44) (lim : t < 4*B) :
    Paired.covered (completePath w b) (fun i => completePath (a i) (c i))
      (Paired.Forest.clamp B q r) t ↔ Paired.covered w a q t := by
  have hi : t/4 < 11 := by omega
  have lo : t/4 < B := by omega
  have digit (i : I) :
      stripDigits (Paired.Forest.clamp B q r).1 i t = stripDigits q.1 i t := by
    simp only [stripDigits,Paths.ordinary,dif_pos hi,Paired.Forest.clamp,if_pos lo]
  have target : Paths.ordinary (Paired.Forest.clamp B q r).2 t = Paths.ordinary q.2 t := by
    simp only [Paths.ordinary,dif_pos hi,Paired.Forest.clamp,if_pos lo]
  unfold Paired.covered Direct
  rw [plays _ _ ht]
  apply or_congr
  · apply exists_congr
    intro i
    change ((completePath (a i) (c i)).site (t+1) = _) ↔ ((a i).site (t+1) = _)
    rw [upTo _ _ (by omega)]
  apply exists_congr
  intro i
  apply and_congr
  · change (nextSite (completePath (a i) (c i)) t = _) ↔ (nextSite (a i) t = _)
    rw [sendTo _ _ ht,plays _ _ ht]
  rw [digit,target]

def firstStop (s stop B : ℕ) (w : Path) (a : I → Path) (q : Ranks I) :=
  (∀ t, s ≤ t → t < stop → Paired.covered w a q t) ∧
  (stop < 4*B → ¬Paired.covered w a q stop)

def repairAt (stop : ℕ) (w : Path) (a : I → Path)
    (b : PhysicalRanks.Column) (c : I → PhysicalRanks.Column) :=
  Joined (paths (fun i => completePath (a i) (c i))) (45-stop) (stop+1)
    (Sibling (completePath w b) stop)

#print axioms beforeBoundary
end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
