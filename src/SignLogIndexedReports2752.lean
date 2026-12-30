import SignLogIndexedRequest2752
import SignLogTreeReports2752

/-! Transfer a counted search span to a comparison report, keeping
the tag, query and target obligations separate. See SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request Report)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def reportSteps : Layer → ℕ
  | .ht2 => 721000000
  | .ht1 => 698000000
  | .ht0 => 674000000

theorem request_room (p : Place) (l : Layer) :
    4 + leafSteps l + (Offers.blocks l + Offers.ordinary l) +
      (684 * Attached.Route.depth p l + 682) ≤ reportSteps l := by
  have depth : Attached.Route.depth p l ≤ 9 :=
    (Lower.depth_bound (Attached.lower l) (Attached.Route.row p l)).2
  have bound : 4 + leafSteps l + (Offers.blocks l + Offers.ordinary l) +
      (684 * 9 + 682) ≤ reportSteps l := by
    have price := LowerLeaf.All.prices l
    unfold leafSteps
    cases l <;> simp only [Prod.mk.injEq] at price <;> rw [price.1,price.2] <;> decide +kernel
  omega

def MatchReport (h : Hash) (v t : MachineState) (l : Layer) (target : ℕ)
    (p base chosen : Place) : Prop :=
  ((evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
    t.getReg .x10 = 1 ∧
    (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
    (∀ u j, Issue.TreePath h l t u j → j ≤ 684 * Attached.Route.depth p l + 682 →
      readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1)) ∧
  ((evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l → t.getReg .x10 = 0)

theorem counted_reports {old decoded v s : MachineState} {p base chosen : Place}
    {n k target : ℕ} {h : Hash} {l : Layer}
    (req : Request retryExtra old decoded p n k l s) (tab : allCounts (Bitmap.mem s))
    (search : Offers.SearchAfter h p l s)
    (compare : ∀ t i qs, Report retryExtra p l s t → allCounts (Bitmap.mem t) →
      Prefix image h (stop l) s t i → TracePrefix h (stop l) s t i qs →
      MatchReport h v t l target p base chosen) :
    Reports h v s l target p base chosen (reportSteps l) := by
  obtain ⟨t,out,_,counts,span⟩ := Offers.request_steps req tab search
  obtain ⟨i,qs,pre,tr,hi⟩ := span.path
  obtain ⟨yes,no⟩ := compare t i qs out counts pre tr
  have room := request_room p l
  exact ⟨t,i,pre,out,yes,no,by omega⟩

#print axioms request_room
#print axioms counted_reports
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
