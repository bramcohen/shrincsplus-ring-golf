import Uniform2754OrderedOuterMultiplier
import Uniform2754OrderedOuterSupport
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
variable [Fintype I] {w : Path} {q : Ranks I} {B N cert : ℕ}

def factor (s B N cert : ℕ) (w : Path) (P : I → Path) (q : Ranks I) :=
  ∑ t ∈ Icc (s+1) (4*B),
    if firstStop (s+1) t B w P q then multiplier s t B N cert w P else 0

omit [DecidableEq I] in
theorem factorNN (s B N cert : ℕ) (w : Path) (P : I → Path) (q : Ranks I) :
    0 ≤ factor s B N cert w P q := by
  unfold factor
  apply sum_nonneg
  intro t _
  split
  · exact multiplierNN ..
  exact le_rfl

theorem rawNN (s : ℕ) (w : Path) (P : I → Path) :
    0 ≤ avg (future s w P) := by
  unfold future avg
  repeat' first | apply div_nonneg _ (by positivity) | apply sum_nonneg; intro i hi
  unfold Masks.ind
  split <;> norm_num

theorem separated (le : s < 4*B) (top : 4*B ≤ 36) (w : Path) (P : I → Path)
    (q : Ranks I) (N cert : ℕ) :
    priced s B N cert w P q ≤ factor s B N cert w P q * avg (future (4*B) w P) := by
  rw [priced]
  split
  next ev =>
    rw [expansion le (by omega),factor,sum_mul]
    refine sum_le_sum fun t ht => ?_
    rw [PartialWord.stopped]
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    split
    next h =>
      exact (rebate hi w P q).trans
        (le_mul_of_one_le_left (rawNN _ _ _) (multiplierPaid ev lo h))
    rw [zero_mul]
  exact mul_nonneg (factorNN ..) (rawNN ..)
#print axioms separated
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
