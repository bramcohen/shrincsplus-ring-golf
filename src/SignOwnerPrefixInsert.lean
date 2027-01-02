import SignOwnerPrefixState

/-! Execute matched in mode 1. This path updates the record and scans
twins but does not append an output pointer. The five-instruction
exit returns directly to seek. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

variable {l : HT3.Loop.Layout} {r n j : Nat} {q : Hash}

open Uniform2752.JoinLabel (divisor)
open HT3.Loop (startRead endRead)

theorem Active.table (a : Active h l r i s) (room : l.r < l.cap) :
    HT3.Matched.Table s l.r 128 ∧ TopHash.start s = w l.a ∧
      TopHash.slot s = w (l.a+32*l.r) := by
  have lo := a.low
  have hi := a.high
  have enough := a.enough
  have al := a.addr
  have bound : l.f ≤ 2^24 := by omega
  have aligned := a.input.aligned.1
  have aa := a.input.aligned.2
  have ptr := a.input.frame
  have pos : TopHash.slot s = w (l.a+32*l.r) := by
    rw [endRead _ _ aligned bound ptr,a.input.endEq]
  have start : TopHash.start s = w l.a := by
    rw [startRead _ _ aligned bound ptr,a.input.start]
  have par : TopHash.parent s = w 0x101040 := by
    rw [TopHash.parent,ptr,← a.input.parentEq]
    exact HT3.Loop.field s _ aligned bound 20
  have modEq : TopHash.modulus s = divisor 128 := by
    rw [TopHash.modulus,par,divisor,← a.input.modulus]
    exact HT3.Loop.field s 0x101040 (by decide) (by decide) 12
  refine ⟨⟨?_,?_,?_,?_,a.input.fit,modEq⟩,start,pos⟩
  · constructor <;> simp only [a.state.frame,par,pos]
    · constructor <;> decide
    · constructor <;> decide
    · constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · rw [small (by omega),show node.toNat = 0x101080 from rfl]; omega
    · rw [small (by omega : 0x101040 ≤ 2^24),small (by omega)]; omega
  · rw [a.state.frame,show node.toNat = 0x101080 from rfl,start,small (by omega)]; omega
  · rw [start,small (by omega)]; exact aa
  · rw [start,pos,small (by omega),small (by omega)]

open OracleComp OracleSpec

/-- The mode-1 variant of the matched execution. The exact run keeps
the evaluated execution equality and the one-block reply. -/
private theorem execute (hash : Hash) (pc : s.pc = loc h.seek 90)
    (pair : TopHash.PairReady s) (tab : HT3.Matched.Table s n 128)
    (mode : s.getReg .x7 = 1) :
    ∃ t k, k ≤ 7*n+2 ∧ OwnerLoop.Run hash s t 1 (60+(k+5)) ∧
      OwnerMatched.Inserted h.seek 90 s t (hash (OwnerMatched.request s)) n 128 := by
  have code := Callback.batch_site h
  have call := pair.call_shared code.pair (pc.trans OwnerMatched.at_entry.symm)
  let y := TopHash.pairState s (OwnerMatched.origin h.seek 90)
  obtain ⟨t,k,bound,st,out⟩ := OwnerMatched.after_hash code pc pair tab (hash (OwnerMatched.request s))
  rw [mode,show TopTwins.charge 1 = 5 by decide] at st
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have suffix : FixedSegment image hash (Eq t) y 1 (47+(k+5)+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  refine ⟨t,k,bound,⟨?_,by omega,?_,?_⟩,out⟩
  · rw [show 60+(k+5) = 13+(47+(k+5)+0) by omega]
    exact .steps call.prep suffix
  · intro fuel
    rw [show fuel+(60+(k+5)-17*1) = fuel+(29+(k+5))+1+13 by omega,
      call.prep.execute,evalWithAnswerFn_map,execute_hash _ call.op call.ports.mode call.valid,
      evalWithAnswerFn_bind,evalWithAnswerFn_map,call.input]
    change ((evalWithAnswerFn hash (Riscv.execute image (fuel+(29+(k+5)))
      (writeHash y (hash (OwnerMatched.request s))))).charge 130 1).charge 13 0 = _
    rw [st.execute,evalWithAnswerFn_map]
    simp only [charge_charge]
    congr 1
    omega
  · intro R steps query join
    have asked := query call.op call.ports.mode call.valid one
    rw [call.input] at asked
    exact join (steps call.prep) (join asked (steps st))

theorem Active.extra (a : Active h l r i s) (room : l.r < l.cap) :
    l.a+32*(l.r+1) ≤ l.d := by have := a.enough; omega

private theorem read_small (s : MachineState) (x : Nat) : (w (read s x)).toNat = read s x := by
  have lt : read s x < 2^32 := (s.getWord32 _).isLt
  rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem insert (a : Active h l r i s) (room : l.r < l.cap)
    (pc : s.pc = loc h.seek 90) (left : TopHash.Span (s.getReg .x17) 16)
    (right : TopHash.Span (s.getReg .x18) 16) (hash : Hash) :
    ∃ t k, OwnerLoop.Run hash s t 1 k ∧ k ≤ 7*l.cap+67 ∧
      OwnerMatched.Inserted h.seek 90 s t (hash (OwnerMatched.request s)) l.r 128 ∧
      t.pc = h.seek ∧ Frame l s t ∧ Active h (size l (l.r+1) (a.extra room)) r i t := by
  obtain ⟨tab,start,pos⟩ := a.table room
  have pair : TopHash.PairReady s :=
    ⟨a.input.ports,a.input.nonroot,tab.space.nodeFrame,left,right⟩
  obtain ⟨t,k,bound,run,out⟩ := execute hash pc pair tab a.state.mode
  have low := a.low
  have hi := a.high
  have sep := a.extra room
  have frame : Frame l s t := by
    refine ⟨fun _ ne => out.regs _ (fun e => ne (List.mem_append.mpr (.inr e))),
      out.regs _ (by decide),?_⟩
    intro x pkt nodeEx _ far
    apply OwnerLoop.beyond tab out x pkt (by rw [a.state.frame]; exact nodeEx)
    rw [start,pos,small (by omega),small (by omega)]
    omega
  have tPtr := frame.frame.trans a.input.frame
  have f : l.f ≤ 2^24 := by rw [a.addr]; decide
  have stEq := out.startEq.trans start
  rw [startRead t _ a.input.aligned.1 f tPtr] at stEq
  have base : read t l.f = l.a := by
    rw [← read_small t l.f,stEq,small (by omega)]
  have used := out.endEq
  rw [endRead t _ a.input.aligned.1 f tPtr,read_small,pos,small (by omega)] at used
  have same (off : Nat) (ok : off = 24 ∨ off = 28) : field t off = field s off := by
    unfold field word
    rw [frame.frame,a.state.frame]
    rcases ok with rfl|rfl <;> rw [OwnerLoop.beyond tab out _
      (by decide) (by rw [a.state.frame]; decide) (.inl (by
        rw [start,small (by omega)]
        exact lt_of_lt_of_le (by decide) low))]
  refine ⟨t,_,run,by omega,out,?_,frame,a.renew frame ((same 24 (.inl rfl)).trans a.state.step)
    a.state.bound (by rw [same 28 (.inr rfl)]; exact a.state.cursor) base (by omega) room sep⟩
  rw [out.pc,a.state.mode,OwnerMatched.destination]; rfl

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
