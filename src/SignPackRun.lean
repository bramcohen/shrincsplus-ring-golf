import SignPackPrefix
import SignPackCommon
import SignPackCall
import SignPackExit

/-! The signer's complete call to the packer, including the caller's two
terminal paths. All digit invocations use the concrete machine proof. -/
namespace Alias29.U2752.Signer.PackRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

/-- Any profile, any field contents. On success x3 and x4 are just below
the first field and at the first bit of the low strip, respectively. -/
theorem body (pc : s.pc = 0x621c) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 79415 ∧
      t.getReg .x1 = s.getReg .x1 ∧ (t.pc = 0x68dc ∨
        (t.pc = 0x68b4 ∧ (s.getReg .x10).toNat < 4 ∧ t.getReg .x2 = s.getReg .x2 ∧
         t.getReg .x3 = 0x6ffe8 ∧ t.getReg .x4 = 640 ∧ t.getReg .x5 = 0x72000 ∧
         t.getReg .x8 = 0x720d0)) := by
  by_cases good : (s.getReg .x10).toNat < 4
  · let k : Fin 4 := ⟨_, good⟩
    have profile : s.getReg .x10 = BitVec.ofNat 64 k.val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    have limit := PackPrefix.cost_le k
    obtain ⟨u,d,c,path,le,bound,save,out⟩ :=
      PackPrefix.run (PackPrefix.of_call PackDigit.call) pc k profile
    rcases out with fail | ⟨here,ready,sp,_,_⟩
    · exact ⟨_,_,_,path,le,by omega,save,.inl fail⟩
    obtain ⟨t,d',c',tail,le',bound',keep,result⟩ :=
      PackCommon.run (PackCommon.digitOfMachine PackDigit.call)
        here ready.field ready.offset ready.temp ready.limit trivial
    refine ⟨_,_,_,path.trans tail,by omega,by omega,keep.trans save,?_⟩
    rcases result with fail | ⟨done,base,field,low,temp,stop,_⟩
    · exact .inl fail
    · exact .inr ⟨done,good,base.trans sp,field,low,temp,stop⟩
  · obtain ⟨t,path,fail,regs,_⟩ := PackPrefix.invalid pc (by omega)
    exact ⟨_,_,_,path,le_rfl,by decide,regs _ (by decide),.inl fail⟩

/-- The loaded profile comes from the word at 0x1900. -/
theorem call (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 79417 ∧
      t.getReg .x1 = 0x74ac ∧ (t.pc = 0x68dc ∨
        (t.pc = 0x68b4 ∧ t.getReg .x5 = 0x72000 ∧ (s.getMem 0x1900).toNat < 4)) := by
  obtain ⟨u,entry,here,ra,profile,_,_⟩ := PackTail.enter pc base
  obtain ⟨t,d,c,path,le,bound,save,out⟩ := body here
  refine ⟨_,_,_,entry.trans path,by omega,by omega,save.trans ra,?_⟩
  rcases out with fail | ⟨done,good,_,_,_,temp,_⟩
  · exact .inl fail
  · exact .inr ⟨done,temp,by rw [← profile]; exact good⟩

/-- The success case refers to the actual pre-copy machine state and
retains the frame for every byte outside the high block. -/
def Output (s t : MachineState) : Prop :=
  (s.getMem 0x1900).toNat < 4 ∧
  ∃ u d c, Steps image s d c u ∧ u.pc = 0x68b4 ∧ u.getReg .x5 = 0x72000 ∧
    readBuffer t 80 2752 = PackTail.signature u ∧
    ∀ p : Word, p.toNat < 2629 ∨ 2832 ≤ p.toNat → t.getByte p = u.getByte p

/-- The exit, final state, and charged cycles are independent of the hash
function and surplus fuel. No precondition is imposed on the profile. -/
theorem run (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0) :
    ∃ e t c, c ≤ 80441 ∧ (e = Exit.failure ∨ (e = Exit.success ∧ Output s t)) ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+80441) s) =
        ⟨e, t, c, 0⟩ := by
  obtain ⟨u,d,c,path,le,bound,ra,out⟩ := call pc base
  rcases out with fail | ⟨done,temp,good⟩
  · refine ⟨.failure,Scan.halt ((PackTail.returned u 0).setPC 0x136c),c+7,by omega,.inl rfl,?_⟩
    intro h fuel
    rw [show fuel+80441 = (fuel+(80441-d-7)+7)+d by omega,
      path.execute, evalWithAnswerFn_map, PackTail.rejected fail ra]
    rfl
  · obtain ⟨t,bytes,frame,halt⟩ := PackTail.packed done temp ra
    refine ⟨.success,t,c+1024,by omega,.inr ⟨rfl,good,_,_,_,path,done,temp,bytes,frame⟩,?_⟩
    intro h fuel
    rw [show fuel+80441 = (fuel+(80441-d-1024)+1024)+d by omega,
      path.execute, evalWithAnswerFn_map, halt]
    rfl

/-- An invalid profile reaches the rejection HALT after exactly eleven
instructions, before either clear loop or any digit call. -/
theorem invalid (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (bad : 4 ≤ (s.getMem 0x1900).toNat) :
    ∃ t : MachineState, t.mem = s.mem ∧ ∀ (h : Hash) (fuel : Nat),
      evalWithAnswerFn h (Riscv.execute image (fuel+11) s) = ⟨.failure,t,11,0⟩ := by
  obtain ⟨u,entry,here,ra,profile,mem,_⟩ := PackTail.enter pc base
  obtain ⟨v,gate,fail,regs,keep⟩ := PackPrefix.invalid here (by rw [profile]; exact bad)
  have link := (regs .x1 (by decide)).trans ra
  refine ⟨Scan.halt ((PackTail.returned v 0).setPC 0x136c),?_,?_⟩
  · exact (show v.mem = u.mem from funext keep).trans mem
  · intro h fuel
    rw [show fuel+11 = (fuel+7)+(2+2) from rfl, (entry.trans gate).execute,
      evalWithAnswerFn_map, PackTail.rejected fail link]
    rfl

/-- The same cost and HASH bounds apply if execution is cut short. -/
theorem terminal (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0) (h : Hash) :
    FixedSegment image h (fun _ => False) s 0 80441 := by
  obtain ⟨u,d,c,path,_,bound,ra,out⟩ := call pc base
  have endAt : (u.pc = 0x68b4 ∧ u.getReg .x5 = 0x72000) ∨ u.pc = 0x68dc := by
    rcases out with fail | ⟨here,temp,_⟩
    · exact .inr fail
    · exact .inl ⟨here,temp⟩
  exact (FixedSegment.steps path (PackTail.terminal ra endAt h)).weaken le_rfl (by omega)

end Alias29.U2752.Signer.PackRun
