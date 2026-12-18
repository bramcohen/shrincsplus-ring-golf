import Uniform2754ChainDetailedPaid
import Uniform2754ChainDetailedCover
import Uniform2754ChainDetailedFinish
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]


theorem checkedRows {blob : Full.Blob} {a : Archive} (cat : Catalog blob)
    (ok : Certified blob a) : Checks a := by
  intro k i b hb s hs hc j hj
  have e : Fintype.card (Fin (i.val+1)) = i.val+1 := Fintype.card_fin _
  have hz : 1 ≤ i.val+1 := Nat.succ_pos i.val
  have cap : i.val+1 ≤ 28 := i.isLt
  have paid := ok _ hz cap _ (widthOK k) b hb
  exact ⟨_,cover cat (widthOK k) hb hs hc (paid _ hc).1 e hz cap j,
    bill (widthOK k) hb e j hj hc paid⟩

theorem closed {blob : Full.Blob} {lo hi : ℚ} (cat : Catalog blob)
    (ok : Certified blob ChainCompact.Page.Dataset.store)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  S9.pooled (checkedRows cat ok) h low high pool
#print axioms closed
end
end Uniform2754.ChainDetailed
