import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleResidualGate
import Alias29ContactsGuardOnly
import Alias29ContactsScale
import Uniform2754FinalOccurrence21
import Uniform2754OutsideTripleRepairProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
open Contacts Batch Finset Tensor
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def failAt (t : ℕ) : Occurrence := fun k n a r =>
 Repair.repair t k n a r ∧ guardEvent k n a r
def parentAt (k : Fin 3) (r : Ticket) (t : ℕ) (x : Ticket) :=
 Pair ((Event.path k x).site t) (Sibling (Event.path k r) t)
variable {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
theorem contact (t : ℕ) (ht : t < 44) (reg : regularHit k n a r) (ok : ¬failAt t k n a r) :
  ∃ i,parentAt k r t (a i) := by
 have h : Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
  by_contra g
  exact ok ⟨⟨reg.1 t ht,g⟩,reg.2⟩
 have stepHit (i : Fin n) (b : Bool) (e : step ((Event.path k (a i)).site t) b =
   Sibling (Event.path k r) t) : parentAt k r t (a i) := by
  cases b
  · exact Or.inl e.symm
  exact Or.inr e.symm
 rcases h with ⟨i,h⟩|⟨i,h,_⟩
 · change (Event.path k (a i)).site (t+1) = _ at h
   rw [(Event.path k (a i)).follows] at h
   exact ⟨i,stepHit i _ h⟩
 exact ⟨i,stepHit i (!(Event.tapes k a).dir i t) h⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
