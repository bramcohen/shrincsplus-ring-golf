import Top2752ScanUseEntry

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

variable {im : Image} {b : Word}

/-- `JoinAt` in the retry pass mode: x7 = 1 at 300. -/
structure JoinAt1 (T : Leaves) (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (s : MachineState) : Prop where
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 1
  env : Env s T (P - 1)
  st : Static s P
  node : Node s P F (joinLR P) (2 * HT3.Frames.capacity P)
  fcap : F.length ≤ HT3.Frames.capacity P
  kl : Kid s (2 * P) le lx cx Lu
  kr : Kid s (2 * P + 1) re ly cy Ru
  /-- Taken as given: OUT. -/
  out : TopBatch.read s (0x92000 + 64 * P + 48) = outAt P
  /-- Taken as given: STOP = OUT + 4 cap. -/
  stop : TopBatch.read s (0x92000 + 64 * P + 56) = outAt P + 4 * HT3.Frames.capacity P
  /-- Taken as given: USED = OUT. -/
  used : TopBatch.read s (0x92000 + 64 * P + 52) = outAt P
  /-- Taken as given. -/
  small : SmallLR F

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

private theorem reg_two (s : MachineState) (r : Reg) (hr : r ≠ .x7) :
    (s.setReg .x7 2).getReg r = s.getReg r :=
  MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by subst e; rfl))

private theorem mem_two (s : MachineState) (p : Word) :
    (s.setReg .x7 2).getMem p = s.getMem p := by
  simp only [MachineState.getMem_setReg]

theorem JoinAt1.two {s : MachineState} (h : JoinAt1 T P F le re lx ly cx cy Lu Ru s) :
    JoinAt T P F le re lx ly cx cy Lu Ru (s.setReg .x7 2) where
  frame := (reg_two s .x4 (by decide)).trans h.frame
  mode := MachineState.getReg_setReg_eq (r := .x7) (by decide)
  env := h.env.keep le_rfl (fun r hr => reg_two s r (fun e => by subst e; revert hr; decide))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) h.env.tree
  st := static_congr (fun _ _ => mem_two s _) h.st
  node := node_congr (fun _ _ => mem_two s _) h.node
  fcap := h.fcap
  kl := h.kl.keep (fun _ _ => mem_two s _) (mem_two s _) (fun _ _ => rfl)
  kr := h.kr.keep (fun _ _ => mem_two s _) (mem_two s _) (fun _ _ => rfl)
  out := h.out
  stop := h.stop
  used := h.used
  small := h.small

theorem JoinAt1.shift {s t : MachineState} (_h : JoinAt1 T P F le re lx ly cx cy Lu Ru s)
    (regs : RegsPreserved TopCombine.scratch s t) :
    RegsPreserved TopCombine.scratch (s.setReg .x7 2) t :=
  fun r hr => (regs r hr).trans (reg_two s r (fun e => hr (by subst e; decide))).symm

#print axioms JoinAt1.two

end Alias29.U2752.Top.Mem
