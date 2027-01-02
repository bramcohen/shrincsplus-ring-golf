import Uniform2752LargeFirstNamedPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
theorem historyMask_shuffle (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path)
    (c : Change) (y : Shuffle t c) (x : p.History k t c) :
    p.historyMask k t w c (p.padHistory k t c y.2 (p.reorder k t c y.1 x)) =
      p.historyMask k t w c x := by
  funext z
  simp only [historyMask,padHistory,reorder,Rank.eval_pad]
  exact congrArg Prod.fst (Rank.eval_permute (Rank.digitsAt z) (Rank.digitsAt z (x z).1)
    (targetDirs w z) ((p.rates k).law z).support (compulsory c z) (x z).2 (y.1 z))

end Tariff
#print axioms Tariff.historyMask_shuffle
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
