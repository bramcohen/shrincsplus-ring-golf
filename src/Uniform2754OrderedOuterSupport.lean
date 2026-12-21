import Uniform2754OrderedOuterEvidence
import Uniform2754OrderedPartialSplice
import Uniform2754OrderedOuterOverlap
import Uniform2754OrderedPartialExpansion
import Alias29PinWord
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

namespace Outer
open Reentry.Partial
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g t : ℕ}

open PartialWord
variable [Fintype I] {N cert B : ℕ}
def priced (s B N cert : ℕ) (w : Path) (P : I → Path) (q : Ranks I) :=
  if evidence s B N cert w P q then avg (required (s+1) B w P q) else 0

theorem supported (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (pre : p.val+1+g < 44)
    (short : 4*B ≤ p.val+4) (top : 4*B ≤ 36)
    (n : Fintype.card I ≤ N) (valid : Wave.valid N cert) (q : Ranks I) :
    avg (required (p.val+1) B (Event.path k x) P q) ≤
      priced p.val B N cert (Event.path k x) (splitPair P i (afterPair k x p g z))
        (duplicate i q) := by
  rw [priced]
  split
  · exact PartialWord.physicalMean q i z u (Nat.lt_succ_self _) pre start first
  next bad =>
    have no (r : Ranks I) (b : PhysicalRanks.Column) (c : I → PhysicalRanks.Column) :
        ¬checkFrom (p.val+1) (Event.path k x) P (Paired.Forest.clamp B q r) b c :=
      fun h => bad (backed i z u start first pre short top n valid q r b c h)
    simp only [required,future,avg,Masks.ind,if_neg (no _ _ _),sum_const_zero,zero_div,le_refl]
#print axioms supported
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
