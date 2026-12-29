import SignTargetDirect2752

/-! All-answers site rule for the direct consumer. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.KeyTreeSep (QAll qall_pure qall_query qall_map qall_bind)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

inductive Reach (cut : MachineState → Prop) (z : MachineState) : MachineState → Prop where
  | refl : Reach cut z z
  | step {s t : MachineState} {i : Instruction} (pre : Reach cut z s)
      (go : ¬ cut s) (op : fetch image s = some i) (next : ordinaryStep s i = some t) :
      Reach cut z t
  | hash {s : MachineState} (pre : Reach cut z s) (go : ¬ cut s)
      (op : fetch image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (ok : hashArgumentsValid s = true) (answer : BitVec 256) :
      Reach cut z (writeHash s answer)

def EverySite (cut : MachineState → Prop) (z : MachineState) (P : Query → Prop) : Prop :=
  ∀ s, Reach cut z s → ¬ cut s → fetch image s = some (.base .ECALL) →
    s.getReg .x5 = 0 → hashArgumentsValid s = true → P (hashInput s)

theorem EverySite.all {cut : MachineState → Prop} {z s : MachineState} {P : Query → Prop}
    (w : EverySite cut z P) (k : ℕ) (pre : Reach cut z s) :
    QAll P (selfRunUntil image cut k s) := by
  induction k generalizing s with
  | zero => exact qall_pure _ _
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact qall_pure _ _
    · rename_i go
      split
      · exact qall_pure _ _
      · rename_i op
        split
        · rename_i test
          simp only [Bool.and_eq_true, decide_eq_true_eq] at test
          refine qall_query _ _ _ (w s pre go op test.1 test.2) ?_
          intro a
          exact qall_map _ _ _ (ih (pre.hash go op test.1 test.2 a))
        · exact qall_pure _ _
      · rename_i i _ op
        split
        · exact qall_pure _ _
        · rename_i t next
          exact qall_map _ _ _ (ih (pre.step go op next))

theorem allAt_of_sites {v : MachineState} {sa : Salt} {a : BitVec 256}
    {p : Place} {P : Query → Prop}
    (top : EverySite (stop .ht2) (start v (0,0,0,p.2.2.2) 0 .ht2) P)
    (middle : ∀ t, EverySite (stop .ht1) (start v (0,0,p.2.2) t .ht1) P)
    (bottom : ∀ t, EverySite (stop .ht0) (start v (0,p.2) t .ht0) P)
    (last : ∀ t, EverySite (fun s => s.pc = 0x1450 ∨ s.pc = 0x136c)
      (ownerStart v sa a p t) P) :
    AllAt v sa a p P where
  top := top.all CYCLE_LIMIT .refl
  middle t := (middle t).all CYCLE_LIMIT .refl
  bottom t := (bottom t).all CYCLE_LIMIT .refl
  last t := by
    unfold owner
    exact qall_bind _ _ _ ((last t).all CYCLE_LIMIT .refl) (fun _ => qall_pure _ _)

end
end Alias29.U2752.Signer.Scan.TargetStages
