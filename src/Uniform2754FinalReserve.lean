import Uniform2754HeaderLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts Batch
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem unscaled {room : ℚ} (h : Fits room) (ok : 0 ≤ room+Draw2754.gain) :
    External.Ledger actualLaw largeLaw (regularCost / Uniform2754.scale)
      (heavyCost / Uniform2754.scale) := by
  obtain ⟨pool,mean,hd⟩ := h
  unfold Draw2754.gain at ok
  refine ⟨?_,?_,?_,?_,?_,lowPos,abovePos,fun k n b => (rangeCover k n b).le⟩
  · unfold Uniform2754.scale
    linarith only [pool,ok]
  · unfold Uniform2754.scale
    linarith only [hd]
  · unfold charge Uniform2754.scale at mean
    linarith only [mean]
  · unfold regularCost charge Uniform2754.scale
    exact le_of_eq (by ring)
  · unfold heavyCost charge Uniform2754.scale Uniform2754.pad
    linarith

#print axioms unscaled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
