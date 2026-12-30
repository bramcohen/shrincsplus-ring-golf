import SignLogOwnerCharges2752

/-! Close either status after packing. See SignLogOwnerCycles2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {im : Image} {h : Hash} {post : MachineState → Prop} {s : MachineState}

theorem status_step (code : TailCode im) (pc : s.pc = 0x74ac) :
    Steps im s 1 1 (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) := by
  have op : fetch im s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
  simp only [CmpOp.eval,bne_iff_ne,show s.getReg .x0 = 0 from rfl]
  rfl

theorem status_pass (code : TailCode im) (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    FixedSegment im h post s 0 4 := by
  have test := status_step code pc
  rw [if_pos ok] at test
  let u := s.setPC 0x74b4
  let v := (s.setReg .x10 0).setPC 0x74b8
  have op : fetch im u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch_at code 2 _ rfl u rfl).trans rfl
  have mode : fetch im v = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at code 3 _ rfl v rfl).trans rfl
  have body : Steps im u 2 2 (packedState s) :=
    .step op rfl (.step mode rfl (.refl _))
  have halt : FixedSegment im h post (packedState s) 0 1 :=
    .closed (.stop (packed_fetch code s) rfl)
  exact .steps (test.trans body) halt

theorem status_fail (code : TailCode im)
    (reject : ∀ t : MachineState, t.pc = 0x136c → FixedSegment im h post t 0 3)
    (pc : s.pc = 0x74ac) (bad : s.getReg .x10 = 0) :
    FixedSegment im h post s 0 5 := by
  have test := status_step code pc
  rw [if_neg (not_not.mpr bad)] at test
  let u := s.setPC 0x74b0
  have op : fetch im u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
    (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have step : ordinaryStep u (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) =
      some (s.setPC 0x136c) := by
    change some (s.setPC (0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
    rw [show 0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)) = 0x136c by decide +kernel]
  have body : Steps im u 1 1 (s.setPC 0x136c) := .step op step (.refl _)
  exact .steps (test.trans body) (reject _ rfl)

#print axioms status_step
#print axioms status_pass
#print axioms status_fail
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
