import Uniform2754OrdinaryHistoryProbePickRefresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

variable (w : Path) (j : ℕ) (hj : j ≤ 7)
    (f : Paired.Mask) (a : H → Path) (y z : Quad)

theorem aheadDir (t : ℕ) (h : t<36) :
    (futurePath w y z false false).dir t = w.dir t := by simp only [futurePath,if_pos h]

include hj in
theorem aheadDuty :
    Duties (futurePath w y z false false) (4*j) f a ↔ Duties w (4*j) f a := by
  unfold Duties
  apply forall_congr'
  intro i
  rw [through36 _ _ _ _ _ _ (by omega : 4*j+i.val ≤ 36),aheadDir _ _ _ _ (by omega : 4*j+i.val-1<36)]

include hj in
theorem aheadDigit (u : H → Fin (radix j)) (v : Fin (radix j)) :
    digitMask a (futurePath w y z false false) j f u v ↔ digitMask a w j f u v := by
  unfold digitMask
  apply forall_congr'
  intro i
  have e : Sibling (futurePath w y z false false) (4*j+i.val) = Sibling w (4*j+i.val) := by
    rw [Sibling,through36 _ _ _ _ _ _ (by omega : 4*j+i.val ≤ 36),aheadDir _ _ _ _ (by omega)]
    rfl
  simp only [Contacts.Direct,GoodSend,e]

include hj in
theorem aheadWord (d : Paired.Mask) (g : Quad → Quad → (H → Path) → ℚ) :
    mean2 (fun y z => avg (realWord (futurePath w y z false false) j f d (g y z) a)) =
      avg (realWord w j f d (fun x => mean2 (fun y z => g y z x)) a) := by
  rw [meanSwitch (fun y z => realWord (futurePath w y z false false) j f d (g y z) a)]
  apply congrArg Reentry.avg
  funext u
  by_cases ok : Duties w (4*j) f a
  · simp only [realWord,aheadDuty _ _ hj,aheadDigit _ _ hj,if_pos ok]
    exact meanMul _ _
  letI : Nonempty Quad := ⟨quadIso.symm (fun _ => false)⟩
  simp only [realWord,aheadDuty _ _ hj,if_neg ok,mean2,avgConst]

#print axioms aheadWord
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
