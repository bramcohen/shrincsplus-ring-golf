import SignLogCapLowerOrient2752
import SignLogCapChildRange2752

/-! The owner root pair: from the scan hit at loc 44 of the owner seek
code, both sides reach the offer entry `l.base` in 5 cycles, through
the branch at loc 90 (`x4 = x6` at the root). A port of
SignLogCapLowerOrient2752 to the owner trees. Cut 7b and 7c of
docs/reduction/Carbon3OwnerWalkLive.md.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk.RootOrient
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def pairPC (l : Tree) : Word := loc l.seek 44
private def edge (l : Tree) : Word := l.base - 576
private def jumpL (_ : Tree) : BitVec 32 := 0x0ac0006f
private def jumpR (_ : Tree) : BitVec 32 := 0x0a00006f

private theorem code (l : Tree) : CodeAt image (pairPC l)
    [0x00071863,0x000a0893,0xfe080913,jumpL l,0xfe080893,0x000a0913,jumpR l] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem branch (l : Tree) : CodeAt image (edge l) [0x24620063] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Tree} {s : MachineState}

def placed (l : Tree) (s : MachineState) (a b : Word) :=
  ((s.setReg .x17 a).setReg .x18 b).setPC l.base

theorem left {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 = 0) :
    Steps image s 5 5 (placed l s (s.getReg .x20) p) :=
  LogHeap.Meter.Orient.orient_left (code l) (branch l) (by cases l <;> rfl) (by cases l <;> rfl)
    pc root partner side

theorem right {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 ≠ 0) :
    Steps image s 5 5 (placed l s p (s.getReg .x20)) :=
  LogHeap.Meter.Orient.orient_right (code l) (branch l) (by cases l <;> rfl) (by cases l <;> rfl)
    pc root partner side

end Alias29.U2752.LogCap.OwnerWalk.RootOrient
