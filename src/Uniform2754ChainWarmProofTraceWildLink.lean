import Uniform2754ChainWarmProofTraceWildCore
import Uniform2754ChainWarmProofTraceUse
import Uniform2754ChainWarmProofTraceWildVector
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

open WarmCore.Token

def fromBook (M : WarmCore.Cube) : Quote := fun l n t j z =>
  Narrow.Carry.ceiling M (l+n) n t j 0 z

theorem oneEq (M : WarmCore.Cube) (l n j t : ℕ) :
    WarmCore.Token.pair (M (l+n) n t) (l+n) j =
      together (fromBook M) l n t j := by
  simp [WarmCore.Token.pair,together,fromBook,Narrow.Carry.ceiling]

theorem hiEq (M : WarmCore.Cube) (l n j t : ℕ) :
    WarmCore.Token.hi (M (l+n) n) (l+n) j t =
      peakN (fun t => together (fromBook M) l n t j) t := by
  induction t with
  | zero => rfl
  | succ t h => rw [WarmCore.Token.hi,peakN,h,oneEq]

theorem blockEq (M : WarmCore.Cube) (l n r k : ℕ) :
    WarmCore.Token.block (M (l+n) n) (l+n) n r k =
    addN (fun j => top (fromBook M) l n j * r^j) k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [WarmCore.Token.block,addN,h,hiEq]
    rfl

theorem cachedEq (M : WarmCore.Cube) (l n w m : ℕ)
    (ok : pairOK (M (l+n) n) (l+n) n w m = true) :
    w = Fallback.lane (fromBook M) large l n ∧ m = Fallback.lane (fromBook M) 1 l n := by
  simp only [pairOK,Bool.and_eq_true,beq_iff_eq,WarmCore.Token.lane,blockEq] at ok
  exact ⟨ok.1.symm,ok.2.symm⟩

#print axioms cachedEq
