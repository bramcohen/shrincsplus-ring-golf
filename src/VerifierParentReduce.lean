import VerifierOrder2752

/-! Reduce the answer at either inline parent HASH. The verifier has
no subroutine return here. Its next instruction copies the low limb. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open PathMerge (post)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1000000

def Site (pc : Word) := pc = 7464 ∨ pc = 11264

theorem Site.reader {pc : Word} (h : Site pc) : Sibling.Site pc :=
  h.elim Or.inl (fun e => .inr (.inr (.inl e)))

theorem Site.reduction {pc : Word} (h : Site pc) :
    CodeAt image (pc + 376) PathMerge.reduce := by
  rcases h with rfl | rfl
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

/-- The frame includes the reader, ordering, packet and reply. -/
def scratch : List Reg := .x22 :: Order.changed

structure Reduced (s u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = s.pc + 416
  node : u.getReg .x11 ++ u.getReg .x10 = PathMerge.parent a
  high : u.getReg .x12 = 0
  index : u.getReg .x22 = s.getReg .x22 >>> 1
  next : u.getReg .x24 = s.getReg .x24 + 32
  regs : RegsPreserved scratch s u
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → u.getMem w = s.getMem w

variable {s t : MachineState} {p : Pair}

private theorem answer_frame (call : Order.AtParent s t p) (a : BitVec 256)
    (w : Word) (hw : w.toNat < 4096 ∨ 4192 ≤ w.toNat) :
    (writeHash t a).getMem w = s.getMem w := by
  have far (v : Word) (lo : 4160 ≤ v.toNat) (hi : v.toNat < 4192) : w ≠ v := by
    rintro rfl
    omega
  rw [writeHash, MachineState.getMem_setPC, call.dst]
  simp only [MachineState.writeWords]
  repeat' rw [MachineState.getMem_setMem_ne]
  · exact call.mem w (by omega)
  all_goals exact far _ (by decide) (by decide)

private theorem answer_value (dst : t.getReg .x12 = 4160) (a : BitVec 256) (pc : Word) :
    let r := post.res.st.toState (writeHash t a) pc
    r.getReg .x11 ++ r.getReg .x10 = PathMerge.parent a := by
  have ptr : (writeHash t a).getReg .x12 = 4160 := dst
  simp only [SymState.toState_getReg, post.res, RegFile.get, E.eval, BinOp.eval, ptr]
  rw [writeHash, dst]
  rfl

/-- The actual ten words after the HASH at PC 7836 or 11636.
The third load supplies the high digit modulo 131. -/
theorem reduce (site : Site s.pc) (call : Order.AtParent s t p) (a : BitVec 256) :
    ∃ u, Steps image (writeHash t a) 10 13 u ∧ Reduced s u a := by
  have pc : (writeHash t a).pc = s.pc + 376 := by
    change t.pc + 4 = _
    rw [call.pc, BitVec.add_assoc]
    rfl
  have ptr : (writeHash t a).getReg .x12 = 4160 := call.dst
  have ok : post.res.obligs (writeHash t a) := by
    simp only [Result.obligs, post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    decide
  have run := symRun_reloc post rfl site.reduction _ pc ok
  rw [show post.res.pc.eval (writeHash t a) = 4136#64 by rfl,
    bv_reloc_off s.pc 376 4136#64 416 rfl] at run
  refine ⟨_, run, rfl, answer_value call.dst a _, rfl, call.index, call.next, ?_,
    answer_frame call a⟩
  have postRegs : RegsPreserved scratch (writeHash t a)
      (post.res.st.toState (writeHash t a) (s.pc + 416)) :=
    SymState.regsPreserved (by decide) _ _
  intro r hr
  rw [postRegs r hr, writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords]
  exact call.regs r hr

end Alias29.U2752.Verifier.Parent
