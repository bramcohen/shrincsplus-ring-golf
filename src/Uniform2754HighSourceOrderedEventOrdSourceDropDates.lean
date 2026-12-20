import Uniform2754HighSourceOrderedEventOrdSourceSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem consecutive_drop (a t c : ℕ) (ds : List (Fin 4)) (hs : consecutive a t ds) :
    consecutive a (t+c) (ds.drop c) := by
  induction c generalizing ds t with
  | zero => simpa
  | succ c ih =>
    cases ds with
    | nil => simp [consecutive]
    | cons d ds =>
      rw [consecutive] at hs
      rw [List.drop_succ_cons,show t+c.succ = t+1+c by omega]
      exact ih _ _ hs.2

theorem block_days (a : ℕ) :
    consecutive a a [0,1,2,3] := by
  simp [consecutive]

#print axioms consecutive_drop
#print axioms block_days
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
