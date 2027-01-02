import VerifierRingPairStart

/-! The binary HASH input. The right child begins at bit 254 and
the left child begins at bit 383. The header and padding stay put. -/
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

abbrev sendPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .or (.bin .or (.bin .srl (.reg .x17) (.c 2#64)) (.bin .sll (.reg .x18) (.c 62#64))) (.bin .sll (.reg .x13) (.c 63#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.bin .or (.bin .srl (.reg .x16) (.c 2#64)) (.bin .sll (.reg .x17) (.c 62#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.bin .sll (.reg .x16) (.c 62#64))), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x7))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x1ae8#64), .ecall, 21, 21⟩
theorem sendPair : (symRun {} (part 77 22) (pc 77) 22) = some sendPair.res := by rfl

def words (header stamp : Word) (left right : Label) : Nat → Word
  | 0 => header
  | 1 => stamp
  | 3 => right.lo <<< (62 : Nat)
  | 4 => (right.lo >>> (2 : Nat)) ||| (right.mid <<< (62 : Nat))
  | 5 => (right.mid >>> (2 : Nat)) ||| (right.hi <<< (62 : Nat)) ||| (left.lo <<< (63 : Nat))
  | 6 => (left.lo >>> (1 : Nat)) ||| (left.mid <<< (63 : Nat))
  | 7 => (left.mid >>> (1 : Nat)) ||| (left.hi <<< (63 : Nat))
  | _ => 0

def packet (s : MachineState) (i : Nat) :=
  words (s.getMem 4096) (serial s i) (node s) (peer s)

def request (s : MachineState) (i : Nat) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (packet s i)

def PacketAt (s t : MachineState) (i : Nat) :=
  ∀ j, j < 8 → t.getMem (4096 + BitVec.ofNat 64 (8*j)) = packet s i j

abbrev Outside (a : Word) := a.toNat < 4096 ∨ a = 4096 ∨ a = 4112 ∨ 4160 ≤ a.toNat

structure Call (s t : MachineState) (i : Nat) : Prop where
  pc : t.pc = 6888
  op : fetch image t = some (.base .ECALL)
  ports : Ports t
  valid : hashArgumentsValid t = true
  data : PacketAt s t i
  query : hashInput t = request s i
  start : t.getReg .x29 = base i (row s i)
  current : t.getReg .x28 = lane i (row s i)
  regs : RegsPreserved temp s t
  mem : ∀ a, Outside a → t.getMem a = s.getMem a

variable {s t u : MachineState} {i : Nat}

private theorem pack (m : Marked s u i) (p : Ports s) :
    PacketAt s (sendPair.res.toState u) i := by
  have src := (m.regs _ (by decide)).trans p.input
  intro j hj
  simp only [Result.toState_getMem,sendPair.res,memEval_cons,memEval_nil,Addr.eval,E.eval,src,
    m.request,m.regs .x13 (by decide),m.regs .x14 (by decide),m.regs .x15 (by decide),
    m.regs .x16 (by decide),m.regs .x17 (by decide),m.regs .x18 (by decide),m.mem]
  interval_cases j <;> first | rfl | exact p.pad

theorem Entry.prepare (f : Entry s i) :
    ∃ t, Steps image s (32+extra i) (32+extra i) t ∧ Call s t i := by
  obtain ⟨u,r,m⟩ := f.mark
  have src := (m.regs _ (by decide)).trans f.ports.input
  have ok : sendPair.res.obligs u := by
    simp only [Result.obligs,sendPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src]
    decide
  have st := run 77 22 sendPair (by decide) u m.pc ok
  have op := symRun_ecall sendPair (atPart 77 22 (by decide)) u ok rfl
  let t := sendPair.res.toState u
  have data : PacketAt s t i := pack m f.ports
  have mem : ∀ a, Outside a → t.getMem a = s.getMem a := by
    intro a h
    rw [← m.mem]
    apply Result.toState_getMem_frame
    simp only [sendPair.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,src] at h <;> exact absurd h (by decide)
  have regs : RegsPreserved temp s t :=
    m.regs.trans (SymState.regsPreserved (clob := temp) rfl u _)
      (fun _ h => h) (fun _ h => h)
  have p : Ports t :=
    ⟨(regs _ (by decide)).trans f.ports.radix,(regs _ (by decide)).trans f.ports.mode,
      src,(regs _ (by decide)).trans f.ports.len,(regs _ (by decide)).trans f.ports.output,
      (mem _ (by decide)).trans f.ports.pad⟩
  rw [show 32 + extra i = 11 + extra i + 21 by omega]
  refine ⟨t,r.trans st,rfl,op,p,?_,data,?_,m.start,m.current,regs,mem⟩
  · rw [hashArgumentsValid,p.input,p.len,p.output]
    decide
  · exact hashInput_eq_mkQuery t 4096 1 le_rfl (packet s i)
      p.input p.len (by decide) (by decide) data

#print axioms Entry.prepare
end Alias29.U2752.Verifier.RingPair
