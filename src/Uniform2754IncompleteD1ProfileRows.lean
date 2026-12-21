import Uniform2754IncompleteD1Stored
import Uniform2754IncompletePrefixRateProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout
variable {q : ℕ} {j : Fin 44} {k : Fin 3} {hn : 0 < q}

def historyMass (a : Layout.Row j k hn) : ℚ :=
  a.2.val.weight / (Fintype.card Ticket : ℚ)

def historyProfile (a : Layout.Row j k hn) : RateCounts := profileOf (j:=j) a.2.val

theorem historySum (j : Fin 44) (k : Fin 3) (hn : 0 < q) (d : ℕ) :
    avg (fun x => rawMoment k j hn x d) =
      ∑ a : Layout.Row j k hn, historyMass a * (historyProfile a).vector d := by
  rw [Fintype.sum_sigma,avg,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [rawMoment,←Finset.sum_attach (Stopped.family k x hn j.isLt),sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [vectorEq _ (rateTier z.val)]
  exact (div_mul_eq_mul_div _ _ _).symm

theorem castPacked (a : Ledger q) (d : ℕ) : (packed a d : ℚ) = a.moment d := rfl

theorem historyMoment (j : Fin 44) (k : Fin 3) (i : Fin 28) (d : ℕ) :
    (moments j k i d : ℚ) =
      (∑ a : Layout.Row j k (Nat.succ_pos i.val),
        historyMass a * (historyProfile a).vector d) * rateScale k j ^ d := by
  rw [moments,castPacked,allMoment,←historySum]
  simp only [scaledMoment,avg,←sum_mul,div_mul_eq_mul_div]

#print axioms historyMoment
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
