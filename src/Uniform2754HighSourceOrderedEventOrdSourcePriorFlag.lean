import Uniform2754HighSourceOrderedEventOrdSourcePriorSilence
import Uniform2754HighSourceOrderedEventOrdSourceContactAllowed
import Uniform2754HighSourceOrderedEventOrdSourcePriorTest
import Uniform2754HighSourceOrderedEventOrdSourcePinOff

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def recorded (d x G : ℕ) (w : Bits G) : Code.Site := ⟨d,1024+x,2^G+encode G w,G⟩

theorem prior_flag {u : Fin 3} {r s : Ticket} {j d x n G : ℕ} {w : Bits G}
    (hw : targetBits u r j G = w) (hp : occupied u r j (d,x) s)
    (hd : d ≤ 6) (hx : x ≤ 64) (hn : n ≤ 10)
    (hh : ¬quiet u r (j+1+d) (j+1+d+n) s) :
    (recorded d x G w).prior (d+n) = true := by
  by_contra h
  apply hh
  apply (silence u r s (j+1+d) (j+1+d+n) (pin_off u r j d x (by omega) (by omega) s hp) _).1
  intro i hi hu b he
  let k := i-(j+1+d)
  have ek : j+1+d+k = i := Nat.add_sub_of_le hi
  rw [←ek] at he
  have hc := contact_allowed hw hp he
  apply h
  apply prior_of_units (recorded d x G w) (show d+k < d+n by omega) b
  have hv := positive_units (recorded d x G w) k (by omega) b hc
  change (recorded d x G w).units (d+k) b = _ at hv
  rw [hv]
  positivity

#print axioms prior_flag
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
