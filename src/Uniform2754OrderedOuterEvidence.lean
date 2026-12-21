import Uniform2754OrderedOuterPreserve
import Uniform2754OrderedOuterDirect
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
def evidence (s B N cert : ℕ) (w : Path) (P : I → Path) (q : Ranks I) :=
  ∀ t, s < t → t < 4*B → ¬Paired.covered w P q t →
    funded t (8-(t-s)) N cert w P

theorem backed (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (pre : p.val+1+g < 44)
    (short : 4*B ≤ p.val+4) (top : 4*B ≤ 36)
    (n : Fintype.card I ≤ N) (valid : Wave.valid N cert)
    (q r : Ranks I) (b : PhysicalRanks.Column) (c : I → PhysicalRanks.Column)
    (h : checkFrom (p.val+1) (Event.path k x) P (Paired.Forest.clamp B q r) b c) :
    evidence p.val B N cert (Event.path k x) (splitPair P i (afterPair k x p g z))
      (duplicate i q) := by
  intro t lt ht miss
  have hi : t < 44 := by omega
  have no : ¬Paired.covered (Event.path k x) P q t :=
    fun a => miss (directCopy i z u start first lt hi pre q a)
  have join := (h.1 t lt hi).resolve_right (fun a => no ((beforeBoundary q r hi ht).mp a))
  refine preserved i z u start first lt (by omega) (fun v => miss (Or.inl v)) ?_
  exact original _ _ b c (by omega) n valid (by omega) join (fun v => no (Or.inl v))
#print axioms backed
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
