import Uniform2754HighSourceOrderedEventOrdSourceTarget
import Uniform2754HighSourceOrderedEventOrdSourceOriented
import Uniform2754HighSourceOrderedEventOrdSourceSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

def targetChild (k : Fin 3) (r : Ticket) (j g : ℕ) :=
  prefixValue (firstFrame k r j) (Event.path k r) (j+1) (g+1)

theorem target_location (k : Fin 3) (r : Ticket) (j g : ℕ) :
    (firstFrame k r j).atSite g ((Event.path k r).site (j+1+g))
      (prefixValue (firstFrame k r j) (Event.path k r) (j+1) g) := by
  simpa only [prefixValue,zero_add,one_mul] using Reentry.Ordinary2754.Triple.flight (x := 1) (Reentry.Ordinary2754.Triple.anchor k r j) g

theorem target_compatible {k : Fin 3} {r : Ticket} {j G : ℕ} {b : Bits G}
    (h : targetBits k r j G = b) (g : ℕ) :
    Compatible (2^G+encode G b) G g (targetChild k r j g) :=
  compatible_turned _ _ _ _ _ _ h

theorem target_schedule {k : Fin 3} {r : Ticket} {c : Code.Clock} {G : ℕ} {b : Bits G}
    (h : targetBits k r c.j G = b) (age x : ℕ) :
    Targets c ⟨age,x,2^G+encode G b,G⟩ (fun d => targetChild k r c.j (c.g d.val)) :=
  fun d _ => target_compatible h (c.g d.val)

#print axioms target_schedule
#print axioms target_location
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
