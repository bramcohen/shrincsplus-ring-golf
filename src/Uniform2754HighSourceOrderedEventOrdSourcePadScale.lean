import Uniform2754HighSourceOrderedEventOrdSourceChargeScale
import Uniform2754HighSourceOrderedEventOrdSourceHistoryCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem pad_scale {u : Fin 3} {r : Ticket} {H : Ticket → Prop} {t : ℕ}
    (hc : Charges u r H t (1/2048)) (a : Code.Site) (g : ℕ)
    (h : a.age+10 < g ∨ a.prior g = true) (b : Bool) :
    probability (fun s => H s ∧ offEvent u r t b s) ≤
      probability H * ((historyRate a g true b : ℚ)/2^48) := by
  apply charge_scale 10 (by decide) 1 _ b
  · norm_num at hc ⊢
    exact hc
  rw [one_mul,←Nat.sub_sub]
  exact history_pad a g h b

theorem eleven_scale {u : Fin 3} {r : Ticket} {H : Ticket → Prop} {t : ℕ}
    (hc : Charges u r H t (1/1024)) (a : Code.Site) (b : Bool) :
    probability (fun s => H s ∧ offEvent u r t b s) ≤
      probability H * ((historyRate a (a.age+11) true b : ℚ)/2^48) := by
  apply charge_scale 9 (by decide) 1 _ b
  · norm_num at hc ⊢
    exact hc
  rw [one_mul,←Nat.sub_sub]
  exact history_eleven a b

#print axioms pad_scale
#print axioms eleven_scale
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
