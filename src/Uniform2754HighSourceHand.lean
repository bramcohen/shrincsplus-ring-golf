import Uniform2754HighSourceDeck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
variable (t : Fin 46) (cut : ℕ) (out : Bool) (a b : Ticket)
def known (t : Fin 46) (cut : ℕ) (a b : Ticket) :=
 (deal a).1=(deal b).1 ∧
 (∀ j : Fin 46, j<t → (deal a).2.1 j=(deal b).2.1 j) ∧
 (∀ j : Fin 11, j.val<cut → (deal a).2.2.1 j=(deal b).2.2.1 j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
