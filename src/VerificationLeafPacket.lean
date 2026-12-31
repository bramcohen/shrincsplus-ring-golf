import Alias29Query
import Alias29StartBase
import VerificationStages

/-! §3.4. A leaf call with three 129-bit inputs. The HASH destination
is word two of the input, leaving the two address words intact. A
repeat changes the kind, removes the three high bits, and clears the
last two words. Its payload is the entire first answer. -/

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

def hi (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

def Packet.head (p : Packet) := 256 + p.layer.val * 4096 + p.leaf.val * 65536

def Packet.input (p : Packet) : Nat → Word
  | 0 => BitVec.ofNat 64 (p.head + (hi p.x + 2 * hi p.y + 4 * hi p.z) * 2^40)
  | 1 => p.tree
  | 2 => p.x.extractLsb' 0 64
  | 3 => p.x.extractLsb' 64 64
  | 4 => p.y.extractLsb' 0 64
  | 5 => p.y.extractLsb' 64 64
  | 6 => p.z.extractLsb' 0 64
  | _ => p.z.extractLsb' 64 64

def Packet.again (p : Packet) (a : Answer) : Nat → Word
  | 0 => BitVec.ofNat 64 (p.head + 2048)
  | 1 => p.tree
  | 2 => a.extractLsb' 0 64
  | 3 => a.extractLsb' 64 64
  | 4 => a.extractLsb' 128 64
  | 5 => a.extractLsb' 192 64
  | _ => 0

theorem Packet.header (p : Packet) (a : Answer) :
    ((p.input 0 <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64 = p.again a 0 := by
  have h : p.head < 2^40 := by unfold head; omega
  rw [BitVec.add_assoc, show 1024#64 + 1024#64 = 2048#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_shl_shr_toNat _ _ (by decide), input, again, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 64-24 ≤ 64)),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  rfl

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

#print axioms Packet.header
#print axioms Ports.reply
#print axioms Ports.frame
end Alias29.U2752.LeafDispatch

-- rss41002
