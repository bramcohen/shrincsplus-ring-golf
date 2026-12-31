import Uniform2754OrdinaryHistoryDrawRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
def pairRate (v : Status) (u : ℕ) : Option Wide.Ticket → Option Wide.Ticket → Bool → ℚ
 | none,none => basicWeight v 1
 | none,some c => fee (32+c.d.val) c.j (options 8 c.j c.n) (c.rate u 8 v)
 | some t,o => chain (28+t.d.val) t.j (options 8 t.j t.n) (t.rate u 7 v) o
section
variable {D R K : Finset X} {v : Status} {a z₈ : ℚ} {l : Run}
end
def preciseRates (U : Finset H) (v : H → Status) (u : ℕ)
    (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) :=
 if j ∈ U then B j (o.2 j) else pairRate (v j) u (o.1 j) (o.2 j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
