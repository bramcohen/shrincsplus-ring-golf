import Uniform2754PairedHighBroad
import Uniform2754PairedHighFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536
def common (k : ℕ) : ℕ :=
 if k = 0 then 7107943354528510883894720457990740485
 else if k = 1 then 2213938187156528419779743200493899892
 else 833222490665676444133240303474717489
def widePrice (u q : ℕ) :=
 _root_.Alias29.FastRows.acc (fun k => _root_.Alias29.PairLite.choose q k * ((u-1)^(q-k) *
  max (Tape.highStart registered u q 0 k) (Tape.highStart registered u q 1 k))) (q+1)
theorem widePriceEq (u q : ℕ) (hu : 1 < u) :
  Tape.result registered u q 0 true = widePrice u q := by
 simp only [Tape.result,Tape.start,Tape.guarded,Tape.flag,Bool.false_eq_true,if_false,if_true,
  Tape.highStartEq _ _ _ _ _ hu,widePrice]
def WideChecks := ∀ k : Fin 3, widePrice (Event.width k) 73 ≤ common k.val * (Event.width k)^73
theorem wideRow (h : WideChecks) (k : Fin 3) : HighRow.Upper k 73 (common k.val) := by
 have hu : 1 < Event.width k := by
  have z := widthOK k
  rcases z with z|z|z <;> omega
 apply HighRow.byTape k 0
 rw [widePriceEq _ _ hu]
 exact h k
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
