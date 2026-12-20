import Uniform2754HighSourceOrderedEventOrdGuardLog
import Uniform2754HighSourceOrderedEventGuardAvg

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def lastSwap (p : Ticket × Fin 255) := (xr p.1 p.2,(Paths.splitRanks p.1.2).2)

theorem last_twice : Function.Involutive lastSwap := by
  rintro ⟨x,r⟩
  simp [lastSwap,xr]

theorem average_last (F : Ticket → ℚ) :
    avg F = avg (fun x => avg (fun r => F (xr x r))) := by
  let f := fun p : Ticket × Fin 255 => F p.1
  have he : avg f = avg (fun p => f (lastSwap p)) := by
    unfold avg
    exact congrArg (· / (Fintype.card (Ticket × Fin 255) : ℚ))
      (Equiv.sum_comp last_twice.toPerm f).symm
  rw [avgProd f,avgProd (fun p => f (lastSwap p))] at he
  simpa only [f,lastSwap,avgConst] using he

theorem rank_past (x : Ticket) (r : Fin 255) : past44 (xr x r) x := by
  simp [past44,xr]

#print axioms average_last
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
