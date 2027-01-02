import OwnerLoopExact2752

/-! Exact mode-zero insertion in an empty list. The scan tests the
end once, so the one-block insertion costs 47 instructions and
194 cycles for every continuation fuel. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OracleComp OracleSpec
open TopSeek (loc)
open TopTwins (endWord)
open TopHash
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {b : Word} {i m : Nat} {s t : MachineState}

private theorem testEmpty (site : Site b i) (pc : s.pc = loc b (i+43))
    (h : TopTwins.Layout s 0) :
    ∃ u, Steps Signer.image s 1 1 u ∧ u.pc = loc b (i+54) ∧
      (∀ r, u.getReg r = s.getReg r) ∧ ∀ x, u.getMem x = s.getMem x := by
  have same : s.getReg .x16 = s.getReg .x8 :=
    BitVec.eq_of_toNat_eq (by simpa using h.toReady.entries)
  have run := TopTwins.testSteps_shared site.twins pc
  rw [if_pos same,show loc b (i+43)+44 = loc b (i+54) from shift 11] at run
  exact ⟨_,run,rfl,fun r => by cases r <;> rfl,fun _ => rfl⟩

private theorem scanEmpty (site : Site b i) (pc : s.pc = loc b (i+43))
    (h : TopTwins.Layout s 0) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps Signer.image s 4 4 t ∧ Scanned b i s t 0 := by
  obtain ⟨u,test,next,reg,mem⟩ := testEmpty site pc h
  have frame : TopTwins.Frame u := by
    constructor <;> rw [reg]
    exacts [h.frame.aligned,h.frame.room]
  obtain ⟨t,steps,w⟩ := finish site next frame
  rw [reg,mode,TopTwins.charge,if_pos rfl] at steps
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,reg,if_pos rfl,endWord,endWord,reg,reg,mem]
  refine ⟨t,test.trans steps,by rw [w.pc,reg],?_,?_,?_,?_,u,
    .inl ⟨fun i hi => by omega,reg _,mem⟩,w.regs _ (by decide),?_⟩
  · intro r hr
    exact (w.regs r (by simp at hr; simp [hr])).trans (reg r)
  · rw [w.cursor,reg,reg]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,reg,if_neg hz]

theorem insert_empty (q : Hash) (site : Site b i) (pc : s.pc = loc b i) (pair : PairReady s)
    (tab : HT3.Matched.Table s 0 m) (mode : s.getReg .x7 = 0) :
    ∃ t, OwnerLoop.Run q s t 1 64 ∧ Inserted b i s t (q (request s)) 0 m := by
  have call := pair.call_shared site.pair (pc.trans at_entry.symm)
  let y := pairState s (origin b i)
  obtain ⟨u,setup,atScan,f,data⟩ := reply site pc pair tab (q (request s))
  obtain ⟨t,scan,done⟩ := scanEmpty site atScan f.layout (f.mode.trans mode)
  have st := setup.trans scan
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have tail : FixedSegment Signer.image q (Eq t) y 1 (51+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  refine ⟨t,⟨.steps call.prep tail,by decide,?_,?_⟩,insert tab f data done⟩
  · intro fuel
    rw [show fuel+(64-17*1) = fuel+(29+4)+1+13 by omega,
      call.prep.execute,evalWithAnswerFn_map,execute_hash _ call.op call.ports.mode call.valid,
      evalWithAnswerFn_bind,evalWithAnswerFn_map,call.input]
    change ((evalWithAnswerFn q (Riscv.execute Signer.image (fuel+(29+4))
      (writeHash y (q (request s))))).charge 130 1).charge 13 0 = _
    rw [st.execute,evalWithAnswerFn_map,charge_charge,charge_charge]
  · intro R steps hash join
    have asked := hash call.op call.ports.mode call.valid one
    rw [call.input] at asked
    exact join (steps call.prep) (join asked (steps st))

end Alias29.U2752.OwnerMatched
