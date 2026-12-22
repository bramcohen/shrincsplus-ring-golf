import Uniform2754HeaderLedger

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754

theorem fits_gain_iff :
    (∃ room : ℚ, Fits room ∧ 0 ≤ room + Draw2754.gain) ↔ Fits (-Draw2754.gain) := by
  constructor
  · rintro ⟨room, ⟨pool, mean, high⟩, ok⟩
    refine ⟨?_, mean, high⟩
    linarith only [pool, ok]
  · intro fit
    exact ⟨_, fit, by simp⟩

#print axioms fits_gain_iff
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
