import Uniform2754OrdinaryHistoryArrivalCut
import Alias29ContactsPairSweep
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
 {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ}
omit [DecidableEq H] [Fintype H] in
def keepFee (u b k : ℕ) (f : Fin 4 → Bool) (mark : Marks H) (Q : Quotes H)
    (i s : Bool) (g : H → Status) :=
 ∑ d : Mask,jointSum g u b f (needMask i d) mark
   (kept (b:=b) k (needMask i d) g
     (quoteWord b d (Q (b+1) (pending d) (paid s d)) g mark)) / (radix b:ℚ)^Fintype.card H
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
