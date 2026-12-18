import Uniform2754OutsideTripleOverlapUnits0
import Uniform2754OutsideTripleOverlapUnits1
import Uniform2754OutsideTripleOverlapUnits2
import Uniform2754OutsideTripleOverlapUnits3

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000

theorem table (b i m : ℕ) (hb : b < 62) (hi : i < 8) (hm : m < 21) : test b i m := by
  by_cases e0 : b < 6
  · have eq := ok0 ⟨b-0,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (0+(b-0)) i m at eq
    rwa [show 0+(b-0)=b by omega] at eq
  by_cases e1 : b < 12
  · have eq := ok1 ⟨b-6,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (6+(b-6)) i m at eq
    rwa [show 6+(b-6)=b by omega] at eq
  by_cases e2 : b < 33
  · have eq := ok2 ⟨b-12,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (12+(b-12)) i m at eq
    rwa [show 12+(b-12)=b by omega] at eq
  by_cases e3 : b < 62
  · have eq := ok3 ⟨b-33,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (33+(b-33)) i m at eq
    rwa [show 33+(b-33)=b by omega] at eq
  omega
#print axioms table

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
