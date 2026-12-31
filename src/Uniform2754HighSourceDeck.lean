import Uniform2754HighSourceDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
abbrev Data := Fin 64 × Bits 46 × Vector11 × Fin 255
def deal : Ticket ≃ Data :=
 Wide.draw.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) splitRanks))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
