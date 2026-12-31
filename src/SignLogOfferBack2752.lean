import SignLogOfferEnter2752


/-! See docs/reduction/SignLogOfferBack2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Stores.UpperOffer (part post saved Same Restored remaining status)
open PathWindow (Quiet)
variable {l : Layer} {s t u v : MachineState} {h : Hash} {k c : Nat}

theorem combine (x : Quiet image (stop l) s u k) (y : Quiet image (stop l) u v c) :
    Quiet image (stop l) s v (k+c) := by
  induction x with
  | refl => rw [Nat.zero_add]; exact y
  | step go op step _ ih =>
    rw [Nat.succ_add]
    exact .step go op step (ih y)

def suffix (l : Layer) : Walk.Blocks :=
  [((parent l).pc 36,(Stores.UpperOffer.code (parent l)).drop 36)]

theorem suffix_old (l : Layer) : Walk.Placed Signer.image (suffix l) := by
  cases l <;> refine ⟨?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem suffix_new (l : Layer) : Walk.Placed image (suffix l) := by
  cases l <;> refine ⟨?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_run {n : Nat} (ok : Walk.short (suffix l) n s.pc)
    (run : Steps Signer.image s k c t) (bound : k ≤ n) : Quiet image (stop l) s t k :=
  (Walk.shorter l (suffix_old l) (suffix_new l) ok run bound).2

private def reload : Result := (symRun {} (part 22 13) 0x1000 13).get (by decide +kernel)

private theorem reload_ok : symRun {} (part 22 13) 0x1000 13 = some reload :=
  (Option.some_get _).symm

theorem restored (pc : s.pc = (parent l).pc 22) :
    ∃ t, Steps Signer.image s 13 13 t ∧ Quiet image (stop l) s t 13 ∧
      t.pc = (parent l).pc 35 ∧ (t.getReg .x9 = 0 ↔ s.getReg .x10 = 4) ∧
      t.getReg .x10 = s.getReg .x10 ∧ Restored s t := by
  let t := post reload s ((parent l).pc 22)
  have run : Steps Signer.image s 13 13 t :=
    Stores.UpperOffer.run (parent l) 22 13 reload_ok (by decide) (by decide) rfl s pc trivial
  have ok : Walk.short (before l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  refine ⟨t,run,(Walk.shorter l (before_old l) (before_new l) ok run le_rfl).2,
    by unfold t; cases l <;> rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  change s.getReg .x10 + 18446744073709551612#64 = (4 : Word) + 18446744073709551612#64 ↔ _
  exact BitVec.add_left_inj _

theorem branch_new (pc : s.pc = (parent l).pc 35) :
    fetch image s = some (.base (.BEQ .x9 .x0 80)) := by
  have placed : CodeAt image ((parent l).pc 35) [0x04048863] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact (CodeAt.fetch_at placed 0 _ rfl _ (pc.trans (BitVec.add_zero _).symm)).trans rfl

theorem go35 (pc : s.pc = (parent l).pc 35) : ¬ stop l s := by
  unfold stop
  rw [pc]
  cases l <;> decide

theorem refused (h : Hash) (pc : s.pc = (parent l).pc 22)
    (four : s.getReg .x10 = 4) (ra : s.getMem 0xb2000 = resultPC l) :
    ∃ t, Prefix image h (stop l) s t 17 ∧ TracePrefix h (stop l) s t 17 [] ∧
      t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨u,_,pre,pos,zero,_,f⟩ := restored pc
  let v := u.setPC ((parent l).pc 55)
  have step : ordinaryStep u (.base (.BEQ .x9 .x0 80)) = some v := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      zero.mpr four,show u.getReg .x0 = 0 from rfl,beq_self_eq_true]
    unfold v
    cases l <;> rfl
  have q : Quiet image (stop l) u v 1 := .step (go35 pos) (branch_new pos) step .refl
  obtain ⟨p,c⟩ := (combine pre q).sound h
  obtain ⟨t,r,d,back,flag,sp,mem⟩ := miss (s := v) (l := l) h rfl f.ctrl
    (by change u.getMem 0xb2000 = _; rw [MachineState.getMem,f.mem]; exact ra)
  exact ⟨t,p.trans r,c.trans d,back,flag,sp.trans f.state,mem.trans f.mem⟩

#print axioms suffix_old
#print axioms suffix_new
#print axioms tail_run
#print axioms restored
#print axioms refused
end Alias29.U2752.SignerLog.Scan.Offers
