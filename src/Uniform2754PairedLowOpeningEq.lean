import Uniform2754PairedLowOpening
import Uniform2754PairedLowMixedEq
import Uniform2754PairedLowSelectRoll
import Uniform2754PairedLowSeven
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired Paired.RapidRank _root_.Alias29.PairLite Tape.P1
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem fromChosen {q D : ℕ} {C : Tape.Rates} {K : Program}
    (e : C = play K q D 9) (k : Fin 3) (a : ℕ)
    (p : Tape.P1.opening (Event.width k) q D C ≤ a * (Event.width k)^q) : LowRow.Upper k q a := by
  apply LowRow.byChosen k D K
  rw [Tape.P1.opening,jointEq,joinedStepEq,e] at p
  exact p

def ReplayAt (t : LowRow.Table) (q : ℕ) := ∃ (D : ℕ) (C : Tape.Rates) (K : Program),
  C = play K q D 9 ∧ ∀ k : Fin 3,
    Tape.P1.opening (Event.width k) q D C ≤ t k.val q * (Event.width k)^q
theorem conclude {t : LowRow.Table} (h : ∀ q, 7≤q → q≤28 → ReplayAt t q) : Beyond t := by
  intro k q a b
  obtain ⟨D,C,K,e,p⟩ := h q a b
  exact fromChosen e k _ (p k)
#print axioms conclude
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
