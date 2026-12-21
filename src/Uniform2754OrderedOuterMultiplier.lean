import Uniform2754OrderedOuterEvidence
import Uniform2754OrderedOuterFraction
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

def multiplier (s t B N cert : ℕ) (w : Path) (P : I → Path) : ℚ :=
  let J := 8-(t-s)
  let D := Wave.threshold N cert (t+1) J
  if t < 4*B ∧ 0 < D then ∑ i, outerFee t J D w (P i) else 1

omit [DecidableEq I] in
theorem multiplierNN (s t B N cert : ℕ) (w : Path) (P : I → Path) :
    0 ≤ multiplier s t B N cert w P := by
  unfold multiplier
  dsimp only
  split
  · exact sum_nonneg fun _ _ => outerNN ..
  exact zero_le_one

theorem multiplierPaid (ev : evidence s B N cert w P q)
    (lo : s < t) (h : firstStop (s+1) t B w P q) : 1 ≤ multiplier s t B N cert w P := by
  unfold multiplier
  dsimp only
  split
  next positive => exact fundedFee (ev t lo positive.1 (h.2 positive.1)) positive.2
  exact le_rfl

theorem rebate (hi : t ≤ 4*B) (w : Path) (P : I → Path) (q : Ranks I) :
    PartialWord.remaining t B w P q ≤ avg (future (4*B) w P) := by
  apply avgMono
  intro r
  apply avgMono
  intro c
  apply avgMono
  intro b
  have free (h : checkFrom (4*B) w P (Paired.Forest.clamp B q r) b c) : checkFrom (4*B) w P r b c := by
      refine ⟨fun u lo top => ?_,h.2⟩
      have v := h.1 u lo top
      simpa only [Paired.covered,Direct,GoodSend,stripDigits,Paths.ordinary,Paired.Forest.clamp,
        if_neg (show ¬ u/4 < B by omega)] using v
  refine indicMono fun h => free ⟨fun u lo top => h.2.1 u ?_ top,h.2.2⟩
  split <;> omega
#print axioms multiplierPaid
#print axioms rebate
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
