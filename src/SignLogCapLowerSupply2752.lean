import SignLogCapLowerBoot2752
import SignLogCapLowerFinish2752
import SignLogCapOfferSupply2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open PathWindow (setupCost)
open Uniform2752.Digest (Place Mark)
open LogCap (CountedSupply)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem lower_search (h : Hash) (p : Place) (l : Layer) :
    OrientedSearch h p l (LogHeap.Meter.Entry p l) := by
  intro s b o entry _
  obtain ⟨u,c,d,left,rest,path,cb,co,pass,stop,again⟩ :=
    LogHeap.Meter.finish_entry h entry
  exact ⟨u,c,d,left,rest,path,cb,co,pass.transfer,congrArg BitVec.toNat pass.pad,stop,again⟩

theorem lower_after (h : Hash) (p : Place) (l : Layer) (s : MachineState) :
    OrientedAfter h p l s := by
  intro u v _ _
  refine ⟨LogHeap.Meter.Entry p l,lower_search h p l,?_⟩
  intro w first
  obtain ⟨b,o,entry,cb,co⟩ := LogHeap.Meter.first_entry p first
  have small : 40 + setupCost l ≤ 200000 := by cases l <;> decide
  have eq : LogHeap.Meter.work l = work l := by cases l <;> rfl
  rw [eq] at co
  exact ⟨b,o,entry,cb,by omega⟩

theorem lower_supply (entry tree : MachineState) (h : Hash) (mark : Mark) (i j : Nat)
    (l : Layer) : CountedSupply entry tree h mark i j l :=
  oriented_supply (fun s _ _ _ p _ _ _ _ => lower_after h p l s)

#print axioms lower_search
#print axioms lower_after
#print axioms lower_supply
end Alias29.U2752.SignerLog.Scan.Offers
