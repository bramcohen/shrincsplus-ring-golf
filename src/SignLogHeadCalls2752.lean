import SignLogHeadTail2752
import SignLowerFrames

/-! The lower call sites, including the unconditional full-list exit. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose)
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def scanPC (l : Layer) : Word := choose l 0x39ec 0x44c0 0x4fc4
def appendPC (l : Layer) : Word := choose l 0x3b88 0x469c 0x51a0
def fullPC (l : Layer) : Word := appendPC l + 72
def missPC (l : Layer) : Word := appendPC l + 628
def tagPC (l : Layer) : Word := appendPC l + 48
def pairPC (l : Layer) : Word := scanPC l + 24
def advancePC (l : Layer) : Word := scanPC l + 52

def scanning (l : Layer) (s : MachineState) :=
  (s.setReg .x1 (scanPC l + 4)).setPC 0x3c18

def appending (l : Layer) (s : MachineState) :=
  (s.setReg .x1 (appendPC l + 4)).setPC 0x3c54

variable {l : Layer} {s t : MachineState} {d p : Word} {xs : List Word}

private theorem jump {w : BitVec 32} {a off : Word} (site : CodeAt image a [w]) (pc : s.pc = a)
    (op : (decodeInstruction w).bind classify = some (.jal .x1 off))
    (cost : (decodeInstruction w).map instructionCycles = some 1) :
    Steps image s 1 1 ((s.setReg .x1 (a+4)).setPC (a+off)) := by
  refine Append.one (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) op cost ?_
  rw [Micro.exec,pc]

theorem scan_call (pc : s.pc = scanPC l) : Steps image s 1 1 (scanning l s) := by
  have site : CodeAt image (scanPC l) [choose l 0x22c000ef 0xf58ff0ef 0xc55fe0ef] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  cases l
  · exact jump (off := 0x3c18 - scanPC .ht2) site pc rfl rfl
  · exact jump (off := 0x3c18 - scanPC .ht1) site pc rfl rfl
  · exact jump (off := 0x3c18 - scanPC .ht0) site pc rfl rfl

theorem append_call (pc : s.pc = appendPC l) : Steps image s 1 1 (appending l s) := by
  have site : CodeAt image (appendPC l) [choose l 0x0cc000ef 0xdb8ff0ef 0xab5fe0ef] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  cases l
  · exact jump (off := 0x3c54 - appendPC .ht2) site pc rfl rfl
  · exact jump (off := 0x3c54 - appendPC .ht1) site pc rfl rfl
  · exact jump (off := 0x3c54 - appendPC .ht0) site pc rfl rfl

theorem full (pc : s.pc = fullPC l) : Steps image s 1 1 (s.setPC (missPC l)) := by
  have site : CodeAt image (fullPC l) [0x22c0006f] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine Append.one (m := .jal .x0 0x22c)
    (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  rw [Micro.exec,pc]
  cases l <;> rfl

theorem scan_root (pc : s.pc = scanPC l) (valid : accessValid (s.getReg .x20 + 24) 4 = true)
    (root : s.getReg .x4 = s.getReg .x6) (cursor : accessValid (Scan.cur s) 4 = true)
    (limit : Scan.saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true)
    (chain : Append.Chain s (Scan.selected s) xs d) :
    ∃ t k, Steps image s k k t ∧ k ≤ 14 ∧ Scan.Result (scanning l s) t := by
  have ready : Scan.Ready (scanning l s) := ⟨rfl,valid,root,cursor,limit⟩
  obtain ⟨t,k,run,hk,out⟩ := Scan.scan Scan.scanSite ready (chain.keep (t := scanning l s) rfl)
  exact ⟨t,_,(scan_call pc).trans run,by omega,out⟩

theorem append_child (pc : s.pc = appendPC l) (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true) (near : Append.parent s = s.getReg .x6)
    (chain : Append.Chain s (Append.bucket s) xs d) :
    ∃ t k, Steps image s k k t ∧ k ≤ 2568 ∧ Append.Outcome (Append.loaded (appending l s)) t d xs 256 := by
  obtain ⟨t,k,run,hk,out⟩ := Append.indexed (s := appending l s) Append.entrySite appendSite
    rfl valid limit near (chain.keep (t := appending l s) rfl)
  exact ⟨t,_,(append_call pc).trans run,by omega,out⟩

theorem scan_dest (out : Scan.Result (scanning l s) t) :
    (Scan.partner s = 0 → t.pc = advancePC l) ∧ (Scan.partner s ≠ 0 → t.pc = pairPC l) := by
  have link : (scanning l s).getReg .x1 = scanPC l + 4 := by
    rw [scanning, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  exact ⟨fun z => (out.advance z).1.trans (by rw [link]; cases l <;> decide),
    fun nz => (out.pair nz).1.trans (by rw [link]; cases l <;> decide)⟩

theorem append_dest (out : Append.Outcome (Append.loaded (appending l s)) t d xs 256) :
    (Append.Accept s xs 256 → t.pc = tagPC l) ∧ (¬ Append.Accept s xs 256 → t.pc = missPC l) := by
  have link : (Append.loaded (appending l s)).getReg .x1 = appendPC l + 4 := by
    rw [Append.loaded, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ Reg.x9 Reg.x1 _ (by decide),
      appending, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  exact ⟨fun ok => (out.saved ok).1.trans (by rw [link]; cases l <;> decide),
    fun bad => (out.miss bad).1.trans (by rw [link]; cases l <;> decide)⟩

#print axioms scan_dest
#print axioms append_dest
end Alias29.U2752.LogHeads
