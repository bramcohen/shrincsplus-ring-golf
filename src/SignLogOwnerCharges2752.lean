import SignLogOwnerFinish2752

/-! Preserve the instruction charge under a change of image.
See SignLogOwnerCycles2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height entry resume height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

theorem dispatch_steps {im : Image} (code : Branches im) (l : Height) (s : MachineState)
    (pc : s.pc = resume l) (ok : s.getReg .x10 = 1) :
    Steps im s 3 3 (dispatched l s) := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (resume l + 4)
  let v := (s.setReg .x6 4).setPC (resume l + 12)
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
  exact .step load one (.step test two (.step test' three (.refl _)))

variable {l : Height} {s : MachineState} {k r : ℕ} {p : Lower.Pairs}

theorem selected_cost (atOwner : OwnerCodec.Returned l r k p s) :
    ∃ t n c, Steps Signer.image (dispatched l s) n c t ∧ n ≤ 670*height l+3 ∧ c ≤ 676*height l+3 ∧
      OwnerPath.Output l r k p s t := by
  let u := dispatched l s
  have mem : u.mem = s.mem := rfl
  have same : OwnerPath.Frame k 0 s u := fun x _ => congrFun mem x
  have room : k+0 ≤ 38 := by have := atOwner.size; omega
  obtain ⟨t,n,c,body,nc,cap,out⟩ := OwnerPath.after_dispatch (l := l) (s := u) rfl atOwner.base
    atOwner.row atOwner.path atOwner.size atOwner.left atOwner.right
    (same.trail room atOwner.trail) (same.table room atOwner.table)
  refine ⟨t,n,c,body,nc,cap,out.pc,out.base,out.child,out.other,out.cursor,out.path,?_,
    fun x hx w => (out.frame x hx w).trans (congrFun mem x)⟩
  intro q hq
  rw [out.strip q hq,same.record_eq room atOwner.trail _ (Nat.sub_le _ _)]

variable {im : Image} {t : MachineState} {n c : ℕ}

theorem pack_steps (code : CodeAt im 0x621c Pack.strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Pack.Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    Steps im s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step tail ih =>
    have safe : Pack.Safe s := by
      rcases start with ok | pc
      · exact ok
      have cost := Pack.no_return (.step op step tail) pc done h
      have := Pack.positive i
      omega
    obtain ⟨op',next⟩ := Pack.shift_one code safe op step
    exact .step op' step (ih next done)

theorem opening_steps (shared : Layout im) (run : Steps Signer.image s n c t)
    (h : Hash) (start : Next s) (done : t.pc = 0x74ac) :
    Steps im s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared.opening here op step
      exact .step op' step (ih next done)
    · exact pack_steps shared.pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)

#print axioms dispatch_steps
#print axioms selected_cost
#print axioms pack_steps
#print axioms opening_steps
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
