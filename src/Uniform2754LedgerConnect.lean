import Uniform2754HeaderLedger
import Alias29ContactsLedger

/-! UNTESTED. The connector from the budget facts to the external ledger. `Fits room` (the output of the chain theorems, with
`0 <= room + Draw2754.gain`) builds `External.Ledger actualLaw largeLaw a d` for the unscaled amounts
`a = (sumFee directFee + reserve) * 10^6` and `d = (pooledCost + 2/10^16) * 10^6`. The scale `4379/4002` and the pad in
`charge` are only a safety factor for the header draw chain: the external ledger fields are the unscaled quantities, so
`a + d <= 22400` follows from the scaled sum `regularCost + heavyCost <= 22400 - room <= 22400 + gain` by dividing by the
scale (`(22400 + gain) / scale < 22400`), the mean bound from `charge (sumFee linearFee) <= 40000` likewise, and
`reg` and `hc` hold with equality. The score fields are `lowPos`, `abovePos` and `rangeCover`, as `assemble` in
`Alias29ContactsLedger`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def unscaledRegular : ℚ := (actualGrid.sumFee Load.directFee + External.reserve) * 10^6
def unscaledHeavy : ℚ := (actualHeavy.pooledCost + 2/10^16) * 10^6

theorem ledger_of_fits {room : ℚ} (h : Fits room) (ok : 0 ≤ room + Draw2754.gain) :
    External.Ledger actualLaw largeLaw unscaledRegular unscaledHeavy := by
  obtain ⟨pool, mean, high⟩ := h
  simp only [Draw2754.gain] at ok
  simp only [regularCost, heavyCost, charge, Uniform2754.scale, Uniform2754.pad] at pool
  simp only [heavyCost, charge, Uniform2754.scale, Uniform2754.pad] at high
  simp only [charge, Uniform2754.scale] at mean
  simp only [unscaledRegular, unscaledHeavy]
  refine ⟨?_, ?_, ?_, ?_, ?_, lowPos, abovePos, fun k n b => (rangeCover k n b).le⟩
  · linarith only [pool, ok]
  · linarith only [high]
  · linarith only [mean]
  · apply le_of_eq
    ring
  · apply le_of_eq
    ring

theorem ledger_exists_of_chain (h : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain) :
    ∃ a d : ℚ, Nonempty (External.Ledger actualLaw largeLaw a d) := by
  obtain ⟨room, f, ok⟩ := h
  exact ⟨_, _, ⟨ledger_of_fits f ok⟩⟩

#print axioms ledger_of_fits
#print axioms ledger_exists_of_chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
