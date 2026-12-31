import SignLogCapOwnerStart2752
/-! The ordinary tree installer completes the ring-to-seek bound.
See docs/reduction/SignLogCapChildNormalized2752.md. -/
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

theorem installedSearch (h : Hash) (a : Parameters s) (menu : SelectedMenu d s v) :
    ∃ t, Charge h v t 0 3519 ∧ SearchStart d s t ∧ LogCap.OwnerStart.Installation d t := by
  obtain ⟨u,r,start⟩ := menu
  obtain ⟨t,run,out,w,pc,steps,ready,stack,pos⟩ := Stores.Owner.LogRows.dispatchInstalled start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  have seek := search_start a ⟨u,r,start⟩ out
  exact ⟨t,cost.weaken (by cases d <;> decide),seek,w,pc,stack,
    ready.link.symm.trans seek.ready.link,pos,ready,steps⟩

end Alias29.U2752.SignerLog.Scan.TargetStages
