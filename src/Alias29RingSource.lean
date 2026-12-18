import Alias29RingSame
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option Elab.async false
set_option maxHeartbeats 16000
set_option maxRecDepth 700
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section

open Fields (Mem physical)
def cleanState (m : Mem) : MachineState :=
  { regs := fun r => if r = .x6 then m 4368#64 else if r = .x7 then m 4360#64 else 0,
    mem := m, pc := 0 }
theorem loadRoute (m : Mem) : (cleanState m).getReg .x6 = (cleanState m).getMem 4368#64 ∧
    (cleanState m).getReg .x7 = (cleanState m).getMem 4360#64 := ⟨rfl,rfl⟩
theorem sourceRaw (m : Mem) (x : Accepted) :
    physical m x 4368#64 = BitVec.ofNat 64 ((Fields.route x).1.val % 2^height x) ∧
    physical m x 4360#64 = BitVec.ofNat 64 (Fields.route x).2.val := ⟨rfl,rfl⟩

theorem lowEq (m n : Mem) (x : Accepted) :
    SameLow (physical m x 5160#64) (physical n x 5160#64) 56 ∧
    ∀ j, j < 46 → extractByte (physical m x (alignToDword (digitAt j))) (byteOffset (digitAt j)) =
      extractByte (physical n x (alignToDword (digitAt j))) (byteOffset (digitAt j)) := by
  unfold physical
  exact ⟨lastSerialized _ _ _,lowRead _ _ _⟩

def SourceEq (t u : MachineState) : Prop :=
    t.getMem 4368#64 = u.getReg .x6 ∧
    t.getMem 4360#64 = u.getReg .x7 ∧
    SameLow (t.getMem 5160#64) (u.getMem 5160#64) 56 ∧
    ∀ j, j < 46 → t.getByte (digitAt j) = u.getByte (digitAt j)
theorem rawMove {t : MachineState} {m n : Mem} (a : t.mem = m)
    (h : m 4368#64 = n 4368#64) (g : m 4360#64 = n 4360#64)
    (f : SameLow (m 5160#64) (n 5160#64) 56 ∧
    ∀ j, j < 46 → extractByte (m (alignToDword (digitAt j))) (byteOffset (digitAt j)) =
      extractByte (n (alignToDword (digitAt j))) (byteOffset (digitAt j))) : SourceEq t (cleanState n) := by
  unfold SourceEq
  rw [(loadRoute n).1,(loadRoute n).2]
  unfold MachineState.getByte MachineState.getMem
  rw [a]
  exact ⟨h,g,f⟩
theorem isSource {t : MachineState} (m n : Mem) (x : Accepted) (a : t.mem = physical m x) :
    SourceEq t (cleanState (physical n x)) :=
  rawMove (n:=physical n x) a ((sourceRaw m x).1.trans (sourceRaw n x).1.symm)
    ((sourceRaw m x).2.trans (sourceRaw n x).2.symm) (lowEq m n x)
theorem sourceValues {s t : MachineState} {x : Accepted} (h : Caller.Signed s t x) : SourceEq t (clean x) :=
  isSource (Caller.saved s (BitVec.ofNat 64 (Fields.coord x).2.2.2.val)) (fun _ => 0) x h.2.2.2.2.2.2
#print axioms sourceValues
end
end Alias29.Images.Ring
