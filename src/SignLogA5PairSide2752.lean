import SignLogA5EndStep2752

/-! The five owner instructions between a found partner and the callback.
See SignLogA5ScanOffer2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer (Tree)
open Alias29.U2752.LogHeads.Append (one)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def rootTree : Height → Tree
  | .four => .four | .five => .five | .six => .six

theorem Paid.rootTree_eq (x : Paid) : rootTree (Attached.Route.height x.p) = x.caller := by
  unfold Attached.Route.height Paid.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

def orderedLeft (s : MachineState) :=
  if s.getReg .x14 = 0 then s.getReg .x20 else s.getReg .x16 - 32

def orderedRight (s : MachineState) :=
  if s.getReg .x14 = 0 then s.getReg .x16 - 32 else s.getReg .x20

def arranged (d : Height) (s : MachineState) :=
  ((s.setReg .x17 (orderedLeft s)).setReg .x18 (orderedRight s)).setPC (d.seek+360)

def atOffer (d : Height) (s : MachineState) := (arranged d s).setPC (rootTree d).base

variable {s : MachineState} {d : Height}

private theorem sideSteps (pc : s.pc = d.seek+176) : Steps image s 4 4 (arranged d s) := by
  have site : CodeAt image (d.seek+176)
      [0x00071863,0x000a0893,0xfe080913,0x0ac0006f,0xfe080893,0x000a0913,0x0a00006f] := by
    cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let a := s.setPC (if s.getReg .x14 = 0 then d.seek+176+4 else d.seek+176+16)
  have test : Steps image s 1 1 a := by
    refine one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    change some (s.setPC (if s.getReg .x14 != 0#64 then s.pc+16 else s.pc+4)) = _
    simp only [pc,bne_iff_ne,ne_eq,ite_not,a]
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases bit : s.getReg .x14 = 0
  · have ap : a.pc = d.seek+176+4 := by simp [a,bit]
    let b := (a.setReg .x17 (s.getReg .x20)).setPC (d.seek+176+8)
    let c := (b.setReg .x18 (s.getReg .x16-32)).setPC (d.seek+176+12)
    have first : Steps image a 1 1 b := by
      refine one (m := .alu .x17 .add (.reg .x20) (.imm 0))
        (CodeAt.fetch_at site 1 _ rfl a ap) rfl rfl ?_
      change some ((a.setReg .x17 (s.getReg .x20 + 0#64)).setPC (a.pc+4)) = _
      rw [BitVec.add_zero,ap]
      cases d <;> rfl
    have second : Steps image b 1 1 c := by
      refine one (m := .alu .x18 .add (.reg .x16) (.imm 18446744073709551584))
        (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
      change some ((b.setReg .x18 (s.getReg .x16 + 18446744073709551584#64)).setPC (b.pc+4)) = _
      rw [minus]
      cases d <;> rfl
    have jump : Steps image c 1 1 (arranged d s) := by
      refine one (m := .jal .x0 172) (CodeAt.fetch_at site 3 _ rfl c rfl) rfl rfl ?_
      rw [Micro.exec,arranged,orderedLeft,orderedRight,if_pos bit,if_pos bit]
      cases d <;> rfl
    exact ((test.trans first).trans second).trans jump
  · have ap : a.pc = d.seek+176+16 := by simp [a,bit]
    let b := (a.setReg .x17 (s.getReg .x16-32)).setPC (d.seek+176+20)
    let c := (b.setReg .x18 (s.getReg .x20)).setPC (d.seek+176+24)
    have first : Steps image a 1 1 b := by
      refine one (m := .alu .x17 .add (.reg .x16) (.imm 18446744073709551584))
        (CodeAt.fetch_at site 4 _ rfl a ap) rfl rfl ?_
      change some ((a.setReg .x17 (s.getReg .x16 + 18446744073709551584#64)).setPC (a.pc+4)) = _
      rw [minus,ap]
      cases d <;> rfl
    have second : Steps image b 1 1 c := by
      refine one (m := .alu .x18 .add (.reg .x20) (.imm 0))
        (CodeAt.fetch_at site 5 _ rfl b rfl) rfl rfl ?_
      change some ((b.setReg .x18 (s.getReg .x20 + 0#64)).setPC (b.pc+4)) = _
      rw [BitVec.add_zero]
      cases d <;> rfl
    have jump : Steps image c 1 1 (arranged d s) := by
      refine one (m := .jal .x0 160) (CodeAt.fetch_at site 6 _ rfl c rfl) rfl rfl ?_
      rw [Micro.exec,arranged,orderedLeft,orderedRight,if_neg bit,if_neg bit]
      cases d <;> rfl
    exact ((test.trans first).trans second).trans jump

theorem offerSteps (pc : s.pc = d.seek+176) (root : s.getReg .x4 = s.getReg .x6) :
    Steps image s 5 5 (atOffer d s) := by
  have site : CodeAt image (d.seek+360) [0x24620063] := by
    cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have branch : Steps image (arranged d s) 1 1 (atOffer d s) := by
    refine one (m := .branch .eq .x4 .x6 576)
      (CodeAt.fetch_at site 0 _ rfl _ (show (arranged d s).pc = d.seek+360+0 from
        (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,CmpOp.eval,show (arranged d s).getReg .x4 = (arranged d s).getReg .x6 from root,
      if_pos (by simp)]
    cases d <;> rfl
  exact (sideSteps pc).trans branch

#print axioms Paid.rootTree_eq
#print axioms offerSteps
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
