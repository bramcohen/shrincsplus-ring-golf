import SignLogArenaRows2752

/-! Execute the common part of one row on the exact-log image. Record
all memory writes and carry the pointer bound into the next iteration. -/

namespace Alias29.U2752.SignerLog.Arena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count choose w pc addr atRow atTip put high low)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {l : Layer} {j : Nat}

/-- The record and index array bounds use the revised capacity.
At offset 56 the upper half stays untouched. -/
def common (l : Layer) (j : Nat) (off old : Word) : Word :=
  if off = 24#64 then 0
  else if off = 16#64 then high old (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000)
  else if off = 56#64 then low old (stop l j)
  else if off = 48#64 then high (low old (output l j)) (output l j)
  else if off = 8#64 then high (low old (limit l j)) (w (LowerFrames.modulus l j))
  else if off = 0#64 then high (low old (w (cursor l j))) (w (cursor l j))
  else old

private theorem put_code (l : Layer) :
    symRun {} (part l (atRow l) 20) (pc l (atRow l)) 20 = some (put l) := by
  cases l <;> rfl

theorem store (hp : s.pc = pc l (atRow l)) (hj : j < count l)
    (a : s.getReg .x4 = addr j) (m : s.getReg .x17 = w (LowerFrames.modulus l j)) :
    Steps image s 20 20 ((put l).toState s) ∧
    ((put l).toState s).pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l) := by
  have h := hj.trans_le (LowerFrames.count_le l)
  have ok : (put l).obligs s := by
    simp only [Result.obligs,put,LowerFrames.install.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,LowerFrames.aligned h a,?_⟩
    all_goals exact LowerFrames.valid h a _ _ (by decide) (by decide) (by decide)
  refine ⟨symRun_sound (put_code l) (here l _ _ (by cases l <;> decide)) s hp ok,?_⟩
  change (if (s.getReg .x17 == 0) then pc l (atTip l) else pc l (atRow l+20)) = _
  simp only [m,beq_iff_eq,LowerFrames.tip_test]
  split_ifs <;> first | rfl | omega

theorem store_mem (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = w (cursor l j)) (m : s.getReg .x17 = w (LowerFrames.modulus l j))
    (c : s.getReg .x18 = w (cap l j)) (off : Word) :
    ((put l).toState s).getMem (addr j + off) =
      common l j off (s.getMem (addr j + off)) := by
  simp only [Result.toState_getMem,put,LowerFrames.install.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,a,ix,ptr,m,c,BitVec.add_right_inj]
  unfold common
  split_ifs <;> first | rfl | (subst off; rfl) | (subst off; rw [BitVec.add_zero]; rfl)

theorem store_next (hj : j < count l) (ptr : s.getReg .x9 = w (cursor l j))
    (c : s.getReg .x18 = w (cap l j)) :
    ((put l).toState s).getReg .x9 = w (cursor l (j+1)) := by
  have val : ((put l).toState s).getReg .x9 = advance l j := by
    simp only [Result.toState_getReg,put,LowerFrames.install.res,RegFile.get,E.eval,
      BinOp.eval,ptr,c]
    rfl
  have bound := (span (show j+1 ≤ count l from hj)).2.1
  apply BitVec.eq_of_toNat_eq
  rw [val,(addresses hj).2.2.2,bv_ofNat_toNat_of_lt (by omega)]

/-- From the first row test to the branch to either child or tip setup.
The bound includes every row test, both assignments and all common stores. -/
theorem select_store (hp : s.pc = pc l 11) (lo : 1 ≤ j) (hi : j < count l)
    (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = w (cursor l j)) :
    ∃ t k, Steps image s k k t ∧ k ≤ choose l 44 48 44 ∧
      t.pc = (if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l)) ∧
      t.getReg .x9 = w (cursor l (j+1)) ∧
      RegsPreserved [.x9,.x16,.x17,.x18,.x19,.x20,.x21] s t ∧
      ∀ off, t.getMem (addr j + off) = common l j off (s.getMem (addr j + off)) := by
  obtain ⟨v,k,row,b,here,m,c,regs,mem⟩ := select hp lo hi ix
  have frame := (regs .x4 (by decide)).trans a
  have idx := (regs .x8 (by decide)).trans ix
  have p := (regs .x9 (by decide)).trans ptr
  obtain ⟨steps,dest⟩ := store here hi frame m
  have cost : choose l 24 28 24 + 20 = (choose l 44 48 44 : Nat) := by cases l <;> rfl
  refine ⟨_,_,row.trans steps,by omega,dest,store_next hi p c,?_,?_⟩
  · have kept : RegsPreserved [.x9,.x19,.x20,.x21] v ((put l).toState v) :=
      SymState.regsPreserved (st := (put l).st) rfl v _
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    exact (kept r (by simp; tauto)).trans (regs r (by simp; tauto))
  · intro off
    rw [store_mem frame idx p m c]
    exact congrArg (common l j off) (congrFun mem _)

#print axioms store
#print axioms store_mem
#print axioms store_next
#print axioms select_store
end Alias29.U2752.SignerLog.Arena
