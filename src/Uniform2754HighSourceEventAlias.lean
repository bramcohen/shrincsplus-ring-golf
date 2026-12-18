import Uniform2754HighSourceCensusRate
/-!
Conditional alias bound for the ordered-cell bound `blockDominance` (rabatelr-1, CH45).
Statement as in `Uniform2754HighSourceOrderedEventObligations.md` §2.2 (bramcohen-w1-CH24 0422f86e).
`TrueStep.m` is a normalised conditional mass, while `aliasAfter` (`Uniform2754HighSourceCensusRate.lean:67`)
is in the unnormalised form `probability (H ∧ hit) ≤ probability H * rate`.  Dividing by `probability Hi` gives the bridge.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- Conditional form of the alias bound, as the pushforward mass `TrueStep.m` needs it. -/
theorem aliasConditional (k : Fin 3) {s t : ℕ} {Hi : Ticket → Prop} (hpos : 0 < probability Hi)
    (hexp : Exposed k s Hi) (hs : s ≤ t) (ht : t ≤ 46) (S : Finset Site) :
    probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) / probability Hi
      ≤ S.card * rateAfter (t - s) := by
  rw [div_le_iff₀ hpos, mul_comm]
  exact aliasAfter hexp hs ht S

#print axioms aliasConditional
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
