import SignMenuParameters2752
import SignLogAppend2752

/-! The failure-log signer executes ordinary ring rows 45 down to 2.
The block count uses the actual degree bytes at entry. On rows packed
from the cap table it specializes to the fixed charge at each height. -/
namespace Alias29.U2752.SignerLog.OrdinaryRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Stores
open Signer.Scan.Stores.Owner (Height)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2600000

theorem installed : CodeAt image 0x6a8c RingRows.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def program : RingRows.Program := ⟨image, installed⟩

def fixed : Height → Nat
  | .four => 780143
  | .five => 793974
  | .six => 807293

theorem fixed_price (h : Height) : RingRows.price h.value.toNat 44 = fixed h := by
  obtain ⟨a,b,c⟩ := RingRows.prices
  obtain ⟨i,j,k,_⟩ := Uniform2754.Calls.exactCosts
  cases h
  · exact a.trans i
  · exact b.trans j
  · exact c.trans k

structure Done (h : Height) (q : Hash) (s t : MachineState) : Prop where
  path : RingRows.RunOn image q s t (RingRows.blocks s h.value.toNat 44)
  pc : t.pc = 0x6cf8
  out : RingRows.Start h.value.toNat 1 t
  frame : RingRows.Frame s t

variable {s t : MachineState} {h : Height} {q : Hash}

theorem run (q : Hash) (hp : s.pc = 0x6a8c) (r : RingRows.Start h.value.toNat 45 s) :
    ∃ t, Done h q s t := by
  obtain ⟨t,path,pc,out,frame⟩ := RingRows.run q hp r program
  exact ⟨t,path,pc,out,frame⟩

variable (r : Done h q s t)
include r

theorem Done.params (p : Menu.Parameters s) : Menu.Parameters t :=
  p.keep (fun a hi => r.frame a (by unfold RingRows.Safe; omega))
    (r.frame _ (by unfold RingRows.Safe; decide))

theorem Done.log {fs : History Place} (inv : Keys.LogInv fs s) : Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  apply r.frame
  unfold RingRows.Safe
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Done.execute
    (packed : RingRows.blocks s h.value.toNat 44 = RingRows.price h.value.toNat 44) :
    ∃ k c, ∀ fuel, evalWithAnswerFn q (Riscv.execute image (fuel+k) s) =
      (evalWithAnswerFn q (Riscv.execute image fuel t)).charge c (fixed h) := by
  have path := r.path
  rw [packed,fixed_price] at path
  exact path.execute

#print axioms installed
#print axioms fixed_price
#print axioms run
#print axioms Done.params
#print axioms Done.log
#print axioms Done.execute
end Alias29.U2752.SignerLog.OrdinaryRows
