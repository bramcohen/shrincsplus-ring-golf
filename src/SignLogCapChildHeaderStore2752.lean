import SignOwnerInnerRows

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension", step 3. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {i j n m cap : Nat} {x : Word}

def HeaderGuard (n : Nat) : Prop :=
  match symRun {} (test false n) 0x1000 (test false n).length with
  | none => False
  | some r => r.st.regs.r18 = .reg .x18 ∧ r.st.regs.r19 = .reg .x19

theorem Effect.headerStore (a : Effect (body false) s t) (c : Cursor i s) :
    t.getMem (framePtr i + 32) = s.getReg .x18 := by
  obtain ⟨r,run,eq⟩ := a
  have same : r = inner.res := Option.some.inj (run.symm.trans inner)
  rw [same] at eq
  rw [eq]
  simp +decide only [SymState.toState_getMem,inner.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,c.ptr,BitVec.add_right_inj,if_false,if_true]

theorem Effect.headerNext (a : Effect (body false) s t) (b : Effect (test false n) t u)
    (valid : HeaderGuard n) :
    u.getReg .x18 = s.getReg .x18 + s.getReg .x19 ∧ u.getReg .x19 = s.getReg .x19 := by
  obtain ⟨r,run,eq⟩ := a
  have same : r = inner.res := Option.some.inj (run.symm.trans inner)
  rw [same] at eq
  obtain ⟨r,run,out⟩ := b
  rw [HeaderGuard,run] at valid
  rw [out]
  simp only [SymState.toState_getReg,RegFile.get,valid.1,valid.2,E.eval]
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem Prior.headerWord (keep : Prior j s t) (lt : i < j) :
    t.getMem (framePtr i+32) = s.getMem (framePtr i+32) := by
  apply keep
  have off : (32 : Word).toNat = 32 := rfl
  rw [BitVec.toNat_add,framePtr,atByte,BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega))

theorem RowTrace.headerAt (walk : RowTrace false n i m s t)
    (valid : Layout (test false n) (.reg .x16) (.reg .x17)) (guard : HeaderGuard n)
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (inc : s.getReg .x19 = atByte (2^16))
    (lt : j < m) :
    t.getMem (framePtr (i+j)+32) = s.getReg .x18 + atByte (j*2^16) := by
  induction walk generalizing j with
  | nil => omega
  | @cons i m s a b t c bound store check rest ih =>
    have changed := (store.move c bound).1
    obtain ⟨mem,_,_,base,_,reg,tg⟩ := check.layout valid
    have h := base.trans (changed.base.trans heap)
    have r := reg.trans (changed.records.trans records)
    have d := tg.trans (changed.tags.trans tags)
    cases j with
    | zero =>
      have later := (rest.installed valid h r d).1
      have keep : Prior (i+1) a b := fun z _ => congrFun mem z
      rw [Nat.add_zero,Nat.zero_mul,show atByte 0 = 0#64 from rfl,BitVec.add_zero]
      exact ((keep.trans later.prior le_rfl).headerWord (by omega)).trans (store.headerStore c)
    | succ j =>
      obtain ⟨add,next⟩ := store.headerNext check guard
      have tail := ih h r d (next.trans inc) (show j < m by omega)
      rw [show i+1+j = i+(j+1) by omega,add,inc,BitVec.add_assoc,
        BitVec.add_comm (atByte (2^16)),atByte,atByte,← BitVec.ofNat_add,← Nat.succ_mul] at tail
      exact tail

end Alias29.U2752.Signer.Scan.Stores.Owner
