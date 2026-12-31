import Alias29PartialWord
import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
def completePath (w : Path) (c : Column) : Path :=
 let d := fun i => if i<44 then w.dir i else if i=44 then c.1 else if i=45 then c.2.1 else false
 let s := Nat.rec (motive := fun _ => Site) (w.site 0) (fun j y => step y (d j))
 ⟨s,d,fun _ => rfl⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
