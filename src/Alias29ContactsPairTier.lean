import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500
variable (k : Fin 3) (n : ℕ)
def more (a : Bucket n) (y : Ticket) : Bucket (n+1) := Fin.cons y a
@[simp] theorem moreAt (a : Bucket n) (y : Ticket) (j : Fin n) :
  more n a y j.succ = a j := by simp [more]
variable (a : Bucket n) (y x : Ticket)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
