import SignLogCapChildRingClear2752
import SignLogCapChildChoiceDispatch2752
import SignLogCapChildChoiceClear2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores
open Stores.Owner (Height OutsideMenu OutsideTree)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (AtSeek Parameters)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {d : Height}

open Stores.Owner.LogRows.ChoiceKeep (Above dispatchAbove)

theorem boundedSearch {p : Fin 4} (h : Hash) (a : Parameters s) (r : RingRows.LogCharge.AtClear d.value.toNat s u)
    (start : AtSelect d u v) (bounds : RingFields p u) :
    ∃ t, Charge h v t 0 3519 ∧ SearchStart d s t ∧ LogCap.OwnerStart.Installation d t ∧
      Above v t ∧ RingFields p t := by
  obtain ⟨t,run,out,inst,frame⟩ := dispatchAbove start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  have seek := search_start a ⟨u,r,start⟩ out
  exact ⟨t,cost.weaken (by cases d <;> decide),seek,inst,frame,
    Stores.Owner.LogRows.Installed.dispatchFields bounds start out⟩

end Alias29.U2752.SignerLog.Scan.TargetStages
