import Alias29Query
import Alias29StartBase
import VerificationStages
namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000
abbrev Answer := BitVec 256
abbrev Node := BitVec 129
structure Packet where
 layer : Fin 4
 tree : Word
 leaf : Fin 4096
 x : Node
 y : Node
 z : Node
structure Ports (s : MachineState) : Prop where
 mode : s.getReg .x5 = 0#64
 src : s.getReg .x10 = 4096#64
 size : s.getReg .x11 = 64#64
 dest : s.getReg .x12 = 4112#64
def Block (s : MachineState) (w : Nat → Word) :=
 ∀ j < 8, s.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = w j
def Reply (t : MachineState) (a : Answer) :=
 t.getMem 4112 = a.extractLsb' 0 64 ∧ t.getMem 4120 = a.extractLsb' 64 64 ∧
 t.getMem 4128 = a.extractLsb' 128 64 ∧ t.getMem 4136 = a.extractLsb' 192 64
structure Frame (s t : MachineState) : Prop where
 regs : RegsPreserved [.x6,.x7] s t
 mem : ∀ w : Word, w.toNat < 4096 ∨ 4160 ≤ w.toNat → t.getMem w = s.getMem w
variable {s t u : MachineState} {w : Nat → Word}
theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
 ⟨fun r h => (b.regs r h).trans (a.regs r h), fun r h => (b.mem r h).trans (a.mem r h)⟩
theorem Ports.after (a : Ports s) (f : Frame s t) : Ports t :=
 ⟨(f.regs .x5 (by decide)).trans a.mode, (f.regs .x10 (by decide)).trans a.src,
  (f.regs .x11 (by decide)).trans a.size, (f.regs .x12 (by decide)).trans a.dest⟩
theorem Ports.valid (r : Ports s) : hashArgumentsValid s = true :=
 hashArgumentsValid_of s 4096 4112 1 r.src r.size r.dest le_rfl
  (by decide) (by decide) (by decide) (by decide)
theorem Ports.query (r : Ports s) (b : Block s w) : hashInput s = mkQuery 1 le_rfl w :=
 hashInput_eq_mkQuery s 4096 1 le_rfl w r.src r.size (by decide) (by decide) b
theorem Ports.reply (r : Ports s) (a : Answer) : Reply (writeHash s a) a := by
 simp only [Reply, writeHash, MachineState.getMem_setPC, r.dest, MachineState.writeWords]
 refine ⟨?_,?_,?_,?_⟩ <;>
  repeat' first | exact MachineState.getMem_setMem_eq |
   rw [MachineState.getMem_setMem_ne (by decide)]
theorem Ports.other (r : Ports s) (a : Answer) (w : Word)
  (h : w.toNat < 4112 ∨ 4144 ≤ w.toNat) : (writeHash s a).getMem w = s.getMem w := by
 simp only [writeHash, MachineState.getMem_setPC, r.dest, MachineState.writeWords]
 repeat' rw [MachineState.getMem_setMem_ne]
 all_goals intro e; subst w; revert h; decide
theorem Ports.frame (r : Ports s) (a : Answer) : Frame s (writeHash s a) :=
 ⟨fun _ _ => rfl, fun w h => r.other a w (by omega)⟩
#print axioms Ports.reply
#print axioms Ports.frame
end Alias29.U2752.LeafDispatch
