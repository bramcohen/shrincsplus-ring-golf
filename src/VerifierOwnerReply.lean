import VerifierOwnerPacket

/-! The owner's one-block call has the 120-bit Merkle reduction
at PC 7380. The ten reply instructions fall through to PC 7420. -/
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open OracleComp

abbrev Away (p : Word) := p.toNat < 4096 ∨ 4192 ≤ p.toNat

structure Reduced (s t : MachineState) (ans : BitVec 256) : Prop where
  pc : t.pc = 7420
  low : t.getReg .x10 = ans.extractLsb' 0 64
  high : t.getReg .x11 = PathMerge.upper ans
  clear : t.getReg .x12 = 0
  regs : RegsPreserved changed s t
  mem : ∀ p, Away p → t.getMem p = s.getMem p

abbrev reduce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.c 131#64))
  let e3 : E := (.bin .sll e2 (.c 56#64))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := (.c 131#64), r10 := (.ld (.reg .x12)), r11 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 8#64)) (.c 8#64)) e3), r12 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1cfc#64), .fuel, 10, 13⟩
theorem reduce : (symRun {} (part 221 10) (pc 221) 10) = some reduce.res := by rfl

variable {s t u : MachineState} {ans : BitVec 256}

theorem Request.reply (a : Request s t) (ans : BitVec 256) :
    ∃ u, Steps image (writeHash t ans) 10 13 u ∧ Reduced s u ans := by
  let v := writeHash t ans
  have hp : v.pc = 7380 := by change t.pc + 4 = _; rw [a.pc];rfl
  have dst : v.getReg .x12 = 4160 := a.dst
  have ok : reduce.res.obligs v := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have st := run 221 10 reduce (by decide) v hp ok
  have read (j : Nat) (hj : j < 4) :
      v.getMem (4160 + BitVec.ofNat 64 (8*j)) = ans.extractLsb' (64*j) 64 := by
    unfold v; rw [writeHash,a.dst]; interval_cases j <;> rfl
  have lo : v.getMem (v.getReg .x12) = ans.extractLsb' 0 64 := by rw [dst];exact read 0 (by decide)
  have mid : v.getMem (v.getReg .x12 + 8#64) = ans.extractLsb' 64 64 := by
    rw [dst]; exact read 1 (by decide)
  have hi : v.getMem (v.getReg .x12 + 16#64) = ans.extractLsb' 128 64 := by
    rw [dst]; exact read 2 (by decide)
  have before : RegsPreserved changed s v := a.regs
  refine ⟨_,st,rfl,lo,?_,rfl,before.trans (SymState.regsPreserved (clob := changed)
    rfl v _) (fun _ h => h) (fun _ h => h),?_⟩
  · simp only [Result.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,mid,hi]
    rfl
  · intro p far
    change v.getMem p = _
    unfold v
    rw [writeHash,a.dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd far (by decide))]
    exact a.mem _ (by unfold Away at far;omega)

theorem Reduced.value (a : Reduced s t ans) :
    (t.getReg .x11 ++ t.getReg .x10).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % 131) * 2^120 := by
  rw [a.high,a.low]
  exact PathMerge.parent_value ans

theorem root (h : Hash) (hp : s.pc = 7260) :
    ∃ t, Reduced s t (h (query s)) ∧ FixedSegment image h (Eq t) s 1 42 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+40) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 172 1 := by
  obtain ⟨u,start,r⟩ := prepare hp
  obtain ⟨t,finish,post⟩ := r.reply (h (hashInput u))
  have one : (hashInput u).blocks = 1 := by rw [r.exact];rfl
  rw [r.exact] at post
  refine ⟨t,post,?_,?_⟩
  · rw [← one]
    exact .steps start (.hash r.op r.mode r.valid (.steps finish (.next rfl)))
  · intro fuel
    rw [show fuel+40 = fuel+10+1+29 from rfl, start.execute,evalWithAnswerFn_map,
      evaluated_hash_step h _ r.op r.mode r.valid,one,finish.execute,evalWithAnswerFn_map,
      Execution.charge_charge,Execution.charge_charge]
    rfl

#print axioms Request.reply
#print axioms Reduced.value
#print axioms root
end Alias29.U2752.Verifier.OwnerRoot
