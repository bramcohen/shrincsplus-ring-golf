import SignLogPackPrefix2752
import SignOwnerCodec

/-! The winning owner status skips the changed failure jump.
See SignLogOwnerReturn2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height entry height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def dispatched (l : Height) (s : MachineState) := (s.setReg .x6 4).setPC (Alias29.U2752.Signer.Scan.OwnerPath.entry l)

structure Branches (im : Image) : Prop where
  test : ∀ l : Height, CodeAt im (OwnerPath.resume l) [0x00400313,0x00651463]
  hit : ∀ l : Height, CodeAt im (OwnerPath.resume l + 12) [0x00051463]

theorem dispatch {im : Image} (code : Branches im) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = OwnerPath.resume l) (ok : s.getReg .x10 = 1) :
    Prefix im h ownerStop s (dispatched l s) 3 := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (OwnerPath.resume l + 4)
  let v := (s.setReg .x6 4).setPC (OwnerPath.resume l + 12)
  have load : fetch im s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _
    rw [pc]
  have test : fetch im u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = 1 from ok,show u.getReg .x6 = 4 from rfl]
    cases l <;> rfl
  have test' : fetch im v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch b v rfl).trans rfl
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some (dispatched l s) := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = 1 from ok,show v.getReg .x0 = 0 from rfl]
    cases l <;> rfl
  have g : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have gu : ¬ ownerStop u := by
    unfold ownerStop
    rw [show u.pc = OwnerPath.resume l + 4 from rfl]
    cases l <;> decide
  have gv : ¬ ownerStop v := by
    unfold ownerStop
    rw [show v.pc = OwnerPath.resume l + 12 from rfl]
    cases l <;> decide
  exact ((Prefix.ordinary g load one).trans (Prefix.ordinary gu test two)).trans
    (Prefix.ordinary gv test' three)

variable {l : Height} {s : MachineState} {k r : ℕ} {p : Lower.Pairs}

theorem selected (atOwner : OwnerCodec.Returned l r k p s) :
    ∃ t n c, Steps Signer.image (dispatched l s) n c t ∧ n ≤ 670*height l+3 ∧
      OwnerPath.Output l r k p s t := by
  let u := dispatched l s
  have mem : u.mem = s.mem := rfl
  have same : OwnerPath.Frame k 0 s u := fun x _ => congrFun mem x
  have room : k+0 ≤ 38 := by have := atOwner.size; omega
  obtain ⟨t,n,c,body,nc,_,out⟩ := OwnerPath.after_dispatch (l := l) (s := u) rfl atOwner.base
    atOwner.row atOwner.path atOwner.size atOwner.left atOwner.right
    (same.trail room atOwner.trail) (same.table room atOwner.table)
  refine ⟨t,n,c,body,nc,out.pc,out.base,out.child,out.other,out.cursor,out.path,?_,
    fun x hx w => (out.frame x hx w).trans (congrFun mem x)⟩
  intro q hq
  rw [out.strip q hq,same.record_eq room atOwner.trail _ (Nat.sub_le _ _)]

#print axioms dispatch
#print axioms selected
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
