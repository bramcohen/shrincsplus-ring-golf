import Uniform2752LargeFirstReadRoom
import Uniform2752LargeFirstReadBoardSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Reads

theorem firstRank_le {G : Type} [Fintype G] (g : G → Interval) (z : G) :
    firstRank g z ≤ Fintype.card G :=
  card_le_univ _

theorem runRank_le {q : ℕ} {t : Timeline} {c : Change} (fit : room q t)
    (g : Runs t c → Interval) (a : Extras t c) : runRank t c g a ≤ q := by
  unfold runRank beforeSet
  refine (card_filter_le ..).trans ?_
  unfold runGroup
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.add_le_add_left (Nat.sub_le ..) _).trans (fit a.1)

#print axioms runRank_le
#print axioms firstRank_le
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
