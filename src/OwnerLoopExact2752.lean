import OwnerLoopCode2752

/-! An evaluated prefix for every continuation fuel. One paired
insertion adds eighteen ordinary cycles above the instruction count
of the non-HASH instructions. The ECALL itself takes one step. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}

open OracleComp OracleSpec
open TopHash
variable {q : Hash} {blocks cycles blocks' cycles' : Nat}

structure Run (q : Hash) (s t : MachineState) (blocks cycles : Nat) : Prop where
  segment : FixedSegment Signer.image q (Eq t) s blocks cycles
  allowance : 17*blocks ≤ cycles
  execute : ∀ fuel, evalWithAnswerFn q
      (Riscv.execute Signer.image (fuel + (cycles-17*blocks)) s) =
    (evalWithAnswerFn q (Riscv.execute Signer.image fuel t)).charge (cycles+130*blocks) blocks

  /-- Embed this exact prefix in another execution relation. Each HASH
  has a valid argument and takes exactly one block. -/
  replay : ∀ {R : MachineState → MachineState → Nat → Prop},
    (∀ {a z : MachineState} {i o : Nat}, Steps Signer.image a i o z → R a z 0) →
    (∀ {a : MachineState}, fetch Signer.image a = some (.base .ECALL) →
      a.getReg .x5 = 0 → hashArgumentsValid a = true → (hashInput a).blocks = 1 →
      R a (writeHash a (q (hashInput a))) 1) →
    (∀ {a x z : MachineState} {l d : Nat}, R a x l → R x z d → R a z (l+d)) →
    R s t blocks

theorem Run.trans (x : Run q s t blocks cycles) (y : Run q t u blocks' cycles') :
    Run q s u (blocks+blocks') (cycles+cycles') := by
  have := x.allowance
  have := y.allowance
  refine ⟨x.segment.bind (by rintro _ rfl; exact y.segment),by omega,?_,?_⟩
  · intro fuel
    rw [show fuel+(cycles+cycles'-17*(blocks+blocks')) =
        fuel+(cycles'-17*blocks')+(cycles-17*blocks) by omega,
      x.execute,y.execute,charge_charge,
      show cycles+130*blocks+(cycles'+130*blocks') = cycles+cycles'+130*(blocks+blocks') by omega]
  · intro R steps hash join
    exact join (x.replay (R := R) steps hash join) (y.replay (R := R) steps hash join)

theorem Run.steps (q : Hash) (st : Steps Signer.image s k k t) : Run q s t 0 k := by
  refine ⟨.steps st (.next rfl),Nat.zero_le _,?_,?_⟩
  · intro fuel
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero,st.execute,evalWithAnswerFn_map]
  · intro R steps _ _
    exact steps st

theorem matched (q : Hash) (site : Site b r) (pc : s.pc = loc b r)
    (pair : PairReady s) (h : HT3.Matched.Table s n m) (mode : s.getReg .x7 = 2) :
    ∃ t k, k ≤ 7*n+2 ∧ Run q s t 1 (60+(k+6)) ∧
      OwnerMatched.Inserted b r s t (q (OwnerMatched.request s)) n m := by
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  let y := pairState s (OwnerMatched.origin b r)
  obtain ⟨t,k,bound,st,out⟩ := OwnerMatched.after_hash site pc pair h (q (OwnerMatched.request s))
  rw [mode,show TopTwins.charge 2 = 6 by decide] at st
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have tail : FixedSegment Signer.image q (Eq t) y 1 (47+(k+6)+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  refine ⟨t,k,bound,⟨?_,by omega,?_,?_⟩,out⟩
  · rw [show 60+(k+6) = 13+(47+(k+6)+0) by omega]
    exact .steps call.prep tail
  · intro fuel
    rw [show fuel+(60+(k+6)-17*1) = fuel+(29+(k+6))+1+13 by omega,
      call.prep.execute,evalWithAnswerFn_map,execute_hash _ call.op call.ports.mode call.valid,
      evalWithAnswerFn_bind,evalWithAnswerFn_map,call.input]
    change ((evalWithAnswerFn q (Riscv.execute Signer.image (fuel+(29+(k+6)))
      (writeHash y (q (OwnerMatched.request s))))).charge 130 1).charge 13 0 = _
    rw [st.execute,evalWithAnswerFn_map]
    simp only [charge_charge]
    congr 1
    omega
  · intro R steps hash join
    have asked := hash call.op call.ports.mode call.valid one
    rw [call.input] at asked
    exact join (steps call.prep) (join asked (steps st))

end Alias29.U2752.OwnerLoop
