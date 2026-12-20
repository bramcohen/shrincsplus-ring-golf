import Uniform2754HighSourceOrderedEventOrdPackTest
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
variable (b h p s labels L book : ℕ)

theorem valid (e : defects b h p s labels L book = 0)
    (i : Fin (Paths.radix b)) :
    matchesAt b h p s labels L book i.val = true := by
  rw [defects,acc_sum,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at e
  have hi := e i.val (mem_range.mpr i.isLt)
  by_contra he
  simp [he] at hi

theorem fields (e : defects b h p s labels L book = 0)
    (i : Fin (Paths.radix b)) :
    let j := slot labels L i.val
    let f := value b h p s i.val
    field book j 0 = f 0 true ∧ field book j 1 = f 1 true - f 0 true ∧
    field book j 2 = f 0 false ∧ field book j 3 = f 1 false - f 0 false := by
  have hi := valid b h p s labels L book e i
  simpa only [matchesAt,Bool.and_eq_true,beq_iff_eq,and_assoc] using hi

#print axioms fields
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
