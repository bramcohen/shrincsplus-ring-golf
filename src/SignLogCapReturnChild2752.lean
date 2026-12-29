import SignLogCapAppend2752

/-! See docs/reduction/SignLogCapReturnChild2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open TopSeek (loc Span)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {z : Site} {s t : MachineState} {d : Word}

private def branchWord : Site → BitVec 32
  | .lower .ht0 => 0xdc038ee3
  | .lower _ => 0xd8038ee3
  | .owner _ => 0xe00380e3

private def atEnd (z : Site) := z.insertPC+48

private theorem outside (pc : s.pc = atEnd z ∨ s.pc = atEnd z+4 ∨ s.pc = atEnd z+8) :
    ¬ z.cut s := by
  cases z with
  | lower l =>
    rintro (e|e) <;> rcases pc with a|a|a <;> rw [a] at e <;> cases l <;> exact absurd e (by decide)
  | owner l =>
    rintro (e|e) <;> rcases pc with a|a|a <;> rw [a] at e <;> cases l <;> exact absurd e (by decide)

def returned (z : Site) (s : MachineState) :=
  ((s.setReg .x16 (s.getReg .x8+32)).setWord32 (s.getReg .x4+4)
    ((s.getReg .x8+32).truncate 32)).setPC (loc z.seek 18)

theorem child (h : Hash) (pc : s.pc = z.insertPC+48)
    (span : Span (s.getReg .x4) 64) (lazy : s.getReg .x7 = 0) :
    Prefix image h z.cut s (z.returned s) 3 := by
  have site : CodeAt image (atEnd z) [0x02040813,0x01022223,branchWord z] := by
    cases z with
    | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let a := (s.setReg .x16 (s.getReg .x8+32)).setPC (atEnd z+4)
  have add : Prefix image h z.cut s a 1 := by
    refine step (m := .alu .x16 .add (.reg .x8) (.imm 32)) (outside (.inl pc))
      (CodeAt.fetch_at site 0 _ rfl s (by rw [BitVec.add_zero]; exact pc)) rfl ?_
    rw [Micro.exec,pc] <;> rfl
  let v := (a.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).setPC (atEnd z+8)
  have store : Prefix image h z.cut a v 1 := by
    refine step (m := .store .w .x4 .x16 4) (outside (.inr (.inl rfl)))
      (CodeAt.fetch_at site 1 _ rfl a rfl) rfl ?_
    have valid : accessValid (a.getReg .x4+4) 4 = true := span.load 4 (by decide) (by decide)
    rw [Micro.exec,StoreKind.width,if_pos valid,show a.pc = atEnd z+4 from rfl,BitVec.add_assoc] <;> rfl
  have jump : Prefix image h z.cut v (z.returned s) 1 := by
    refine step (m := .branch .eq .x7 .x0 (loc z.seek 18 - (atEnd z+8)))
      (outside (.inr (.inr rfl))) (CodeAt.fetch_at site 2 _ rfl v rfl) ?_ ?_
    · cases z with
      | lower l => cases l <;> rfl
      | owner l => cases l <;> rfl
    · have pass : v.getReg .x7 = v.getReg .x0 := lazy
      simp only [Micro.exec,CmpOp.eval,beq_iff_eq,if_pos pass]
      rw [show v.pc = atEnd z + 8 from rfl,BitVec.add_comm (atEnd z + 8),
        BitVec.sub_add_cancel]
      rfl
  exact (add.trans store).trans jump

theorem Inserted.child (a : Inserted z s t d) (h : Hash) (span : Span (s.getReg .x4) 64)
    (lazy : s.getReg .x7 = 0) :
    Prefix image h z.cut t (z.returned t) 3 ∧
    (z.returned t).pc = loc z.seek 18 ∧
    (z.returned t).mem = (t.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).mem := by
  refine ⟨Site.child h a.pc (by rw [a.regs .x4 (by decide)]; exact span)
    ((a.regs .x7 (by decide)).trans lazy),rfl,?_⟩
  unfold returned
  rw [a.regs .x4 (by decide),a.regs .x8 (by decide)]
  rfl

end Alias29.U2752.LogHeads.Bucket.Site
