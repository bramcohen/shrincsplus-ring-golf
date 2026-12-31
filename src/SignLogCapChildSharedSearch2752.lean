import SignLogCapChildRingSearch2752
import SignLogCapChildNamedMove2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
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

open Stores.Owner.LogRows.Installed (LabelLanes)

theorem copiedLanes {w y : MachineState} (first : AtSelect d u v) (second : Dispatched d v t)
    (left : Row2.Output w y d.value.toNat) (right : Row2.Output w u d.value.toNat) :
    LabelLanes d y t := by
  obtain ⟨z,tree,_,_,_,_,mem⟩ := second.tree
  intro i hi k lane
  have size : d.count = 2^d.value.toNat := by cases d <;> rfl
  rw [size] at hi
  have cap : 2^d.value.toNat ≤ 64 := by cases d <;> decide
  have hk := lane.bounds.1
  let x := Row2.dst .labels i+k
  have addr : 0x44000 ≤ x.toNat ∧ x.toNat < 0x48000 := by
    unfold x
    rw [Row2.dst,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have ne : x ≠ 0x18f8 := by intro eq; rw [eq] at addr; exact absurd addr.1 (by decide)
  have packet : x ≠ 0x2008 := by intro eq; rw [eq] at addr; exact absurd addr.1 (by decide)
  have keep : t.getMem x = u.getMem x :=
    (tree.frame x ⟨packet,by omega,by omega⟩ (by unfold Beyond;omega)).trans
      ((mem x ne).trans (first.frame _ (by unfold OutsideMenu;omega)))
  exact keep.trans ((right.label i hi k lane).trans (left.label i hi k lane).symm)

theorem sharedSearch {w y : MachineState}
    (left : Row2.Output w y d.value.toNat) (right : Row2.Output w u d.value.toNat) {p : Fin 4} (h : Hash) (a : Parameters s) (r : RingRows.LogCharge.AtClear d.value.toNat s u)
    (start : AtSelect d u v) (bounds : RingFields p u) :
    ∃ t, Charge h v t 0 3519 ∧ SearchStart d s t ∧ LogCap.OwnerStart.Installation d t ∧
      Above v t ∧ RingFields p t ∧ LabelLanes d y t := by
  obtain ⟨t,run,out,inst,frame⟩ := dispatchAbove start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  have seek := search_start a ⟨u,r,start⟩ out
  exact ⟨t,cost.weaken (by cases d <;> decide),seek,inst,frame,
    Stores.Owner.LogRows.Installed.dispatchFields bounds start out,copiedLanes start out left right⟩

end Alias29.U2752.SignerLog.Scan.TargetStages
