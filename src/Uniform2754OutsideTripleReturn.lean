import Uniform2754OrdinaryHistorySplitThree
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
abbrev Draw := Fin 3 → Ticket
variable {n : ℕ}
def replace (v : Names n) (a : Bucket n) (x : Draw) : Bucket n := fun h =>
 if m : ∃ i, v.2 i = h then x m.choose else a h
@[simp] theorem at_name (v : Names n) (a : Bucket n) (x : Draw) (i : Fin 3) :
    replace v a x (v.2 i) = x i := by
  have h : ∃ l, v.2 l = v.2 i := ⟨i,rfl⟩
  rw [replace,dif_pos h,v.2.injective h.choose_spec]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
