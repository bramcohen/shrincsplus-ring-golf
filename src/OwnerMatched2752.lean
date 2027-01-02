import OwnerMatchedScan2752
import PaidSignPaths

/-! A nonroot matched pair at any owner height or lower tree site.
Both the lockstep and fixed-HASH runs cross the same actual ECALL. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopHash HT3.Matched
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopTwins (charge)

def request (s : MachineState) := packet (pairWords s)

private theorem packetWord {x : Word} {a : BitVec 256} (h : PairReady s)
    (j : Nat) (hj : j < 8) :
    (pairResult s x a).getMem (0x2000 + BitVec.ofNat 64 (8*j)) = pairWords s j := by
  have dst : (pairState s x).getReg .x12 = 0x2040 := h.dst
  simp only [pairResult,parsed,SymState.toState_getMem,reduce.res,pairTail.res,memEval_nil,
    writeHash,dst,MachineState.getMem_setPC,MachineState.writeWords]
  interval_cases j <;>
    repeat' rw [MachineState.getMem_setMem_ne (by decide)]
  all_goals
    simp only [pairState,SymState.toState_getMem,pair.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,h.src]
    rfl

theorem reply (site : Site b i) (pc : s.pc = loc b i) (pair : PairReady s) (h : Table s n m)
    (a : BitVec 256) :
    ∃ t, Steps Signer.image (writeHash (pairState s (origin b i)) a) 29 47 t ∧
      t.pc = loc b (i+43) ∧ Fresh s t a n m ∧ Receipt s t a := by
  obtain ⟨run,next,data⟩ := pair.reply_shared site.pair (pc.trans at_entry.symm) a
  obtain ⟨space,pos,md⟩ := h.space.move data.toFrame
  have entry := data.entry space h.fit (md.trans h.modEq) (origin b i)
  have saved := space.steps_shared site.pair next
  have f := fresh (a := a) h ⟨_,data,pos,entry⟩
  have below (z : Word) (hz : z.toNat < 0x2060) :
      (stored (pairResult s (origin b i) a) (origin b i)).getMem z =
        (pairResult s (origin b i) a).getMem z :=
    entry.mem z (.inl (lt_of_lt_of_le hz space.dest.lo))
  refine ⟨_,run.trans saved,?_,f,⟨⟨?_,?_⟩,?_,(below _ (by decide)).trans data.tree⟩⟩
  · change origin b i + 308 = _
    rw [← shift 43,← at_entry,BitVec.add_assoc]
    rfl
  · exact ⟨(entry.kept _ (by decide)).trans data.mode,(entry.kept _ (by decide)).trans data.src,
      (entry.kept _ (by decide)).trans data.bytes,(entry.kept _ (by decide)).trans data.dst,
      (entry.kept _ (by decide)).trans data.radix⟩
  · intro j hj
    rw [below]
    · exact data.words j hj
    interval_cases j <;> decide
  · intro j hj
    rw [below]
    · exact packetWord pair j hj
    interval_cases j <;> decide

/-- After the HASH call, 29 instructions reduce the answer and store it.
Then k instructions compare the old records, followed by the dispatch. -/
theorem after_hash (site : Site b i) (pc : s.pc = loc b i) (pair : PairReady s)
    (h : Table s n m) (a : BitVec 256) :
    ∃ t k, k ≤ 7*n+2 ∧
      Steps Signer.image (writeHash (pairState s (origin b i)) a)
        (29 + (k+charge (s.getReg .x7))) (47 + (k+charge (s.getReg .x7))) t ∧
      OwnerMatched.Inserted b i s t a n m := by
  obtain ⟨u,run,next,f,r⟩ := reply site pc pair h a
  obtain ⟨t,k,tail,bound,out⟩ := scan site next f.layout
  rw [f.mode] at tail
  exact ⟨t,k,bound,run.trans tail,OwnerMatched.insert h f r out⟩

theorem run (site : Site b i) (pc : s.pc = loc b i) (pair : PairReady s) (h : Table s n m) :
    SimRun Signer.image s (hQuery (request s)) (43 + (7*n+2+charge (s.getReg .x7)))
      (fun t a cost => OwnerMatched.Inserted b i s t a n m ∧
        ∃ k ≤ 7*n+2, cost = ⟨43 + (k+charge (s.getReg .x7)),190 + (k+charge (s.getReg .x7)),1,1⟩) := by
  have call := pair.call_shared site.pair (pc.trans at_entry.symm)
  refine (SimRun.then_steps_var (M := 29+(7*n+2+charge (s.getReg .x7))) call.sim
    (Q := fun t a cost => OwnerMatched.Inserted b i s t a n m ∧
      ∃ k ≤ 7*n+2, cost = ⟨43 + (k+charge (s.getReg .x7)),190 + (k+charge (s.getReg .x7)),1,1⟩)
    ?_).conseq (by omega) (fun _ _ _ r _ => r)
  rintro _ a _ ⟨rfl,rfl⟩ _
  obtain ⟨t,k,bound,steps,out⟩ := after_hash site pc pair h a
  refine ⟨_,_,t,?_,steps,out,k,bound,?_⟩
  · omega
  · simp only [ExecCost.add,← Nat.add_assoc]

/-- The fixed-HASH witness exposes the same computed reply and a uniform
bound on ordinary cycles, in addition to the one charged compression. -/
theorem fixed (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (h : Table s n m) :
    ∃ t k, k ≤ 7*n+2 ∧ FixedSegment Signer.image q (Eq t) s 1
      (60 + (k+charge (s.getReg .x7))) ∧
      OwnerMatched.Inserted b i s t (q (request s)) n m := by
  have call := pair.call_shared site.pair (pc.trans at_entry.symm)
  obtain ⟨t,k,bound,steps,out⟩ := after_hash site pc pair h (q (request s))
  have one : (hashInput (pairState s (origin b i))).blocks = 1 := by rw [call.input]; rfl
  have tail : FixedSegment Signer.image q (Eq t) (pairState s (origin b i)) 1
      (47+(k+charge (s.getReg .x7))+0) := by
    rw [← one,← Nat.add_zero (hashInput (pairState s (origin b i))).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [call.input]
    exact .steps steps (.next rfl)
  refine ⟨t,k,bound,?_,out⟩
  rw [show 60+(k+charge (s.getReg .x7)) = 13+(47+(k+charge (s.getReg .x7))+0) by omega]
  exact .steps call.prep tail

theorem piece (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (h : Table s n m) :
    PaidSign.Piece Signer.image q
      (fun t => OwnerMatched.Inserted b i s t (q (request s)) n m) s 1 := by
  obtain ⟨t,k,_,path,out⟩ := fixed q site pc pair h
  have head : PaidSign.Piece Signer.image q (Eq t) s 1 := ⟨_,path⟩
  refine PaidSign.Piece.bind (c := 0) head ?_
  rintro _ rfl
  exact ⟨0,.next out⟩

theorem Inserted.controls {a : BitVec 256} (out : OwnerMatched.Inserted b i s t a n m) :
    t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
    t.getReg .x27 = 131 ∧ t.getMem 0x2008 = s.getMem 0x2008 :=
  ⟨out.regs _ (by decide),out.regs _ (by decide),out.receipt.radix,out.receipt.tree⟩

end Alias29.U2752.OwnerMatched
