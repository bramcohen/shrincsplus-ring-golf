import ReaderPassingPairs2752
import ReaderPassingBank2752

/-! Both leaf dispatch branches and the whole passing bank through PC 11008.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
open OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open LeafDispatch (ordinary rest)
variable {s u v : MachineState} {l : Fin 4} {xs : Ends} {k : Fin 4} {sig : Wire.Sig2752 k}
  {p : Packet}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList queryList_bind)

theorem Ready.leaf_calls (r : Ready v p) (h : Hash) :
    ∃ t, LeafDispatch.Output v t (evalWithAnswerFn h p.run) ∧
      PrefixCalls h image v t (queryList h p.run) := by
  have q := r.first
  have ask := hash_calls h q.op q.mode q.valid
  rw [q.input] at ask
  have path := r.path (h p.query)
  rw [Packet.run,evalWithAnswerFn_bind,queryList_bind,evalWithAnswerFn_hQuery,Packet.next]
  by_cases flag : candidate.doubled p.layer = true
  · rw [if_pos flag] at path
    obtain ⟨t,st,q',done⟩ := path
    have again := hash_calls h q'.op q'.mode q'.valid
    rw [q'.input] at again
    simp only [if_pos flag,evalWithAnswerFn_hQuery]
    exact ⟨_,done _,ask.trans ((steps_calls h st).trans again)⟩
  · rw [if_neg flag] at path
    obtain ⟨t,st,out⟩ := path
    simp only [if_neg flag,evalWithAnswerFn_pure]
    exact ⟨t,out,ask.trans (steps_calls h st)⟩

theorem Entry.leaf_calls (e : Entry s u l xs) (fields : FixedWire.Fields u sig) (h : Hash) :
    ∃ z, Done s u z l (evalWithAnswerFn h (packet s sig l xs).run) ∧
      PrefixCalls h image u z (queryList h (packet s sig l xs).run) := by
  obtain ⟨t,out,run⟩ := (e.ready fields).leaf_calls h
  obtain ⟨st,done⟩ := e.finish out
  refine ⟨_,done,?_⟩
  simpa only [List.nil_append,List.append_nil] using
    (steps_calls h e.steps).trans (run.trans (steps_calls h st))

#print axioms Ready.leaf_calls
#print axioms Entry.leaf_calls
end Alias29.U2752.Verifier.Leaf
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open LayerBudget (Before After blocks charges)
open FirstPlain (bits)
open PathBudget (treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
variable {h : Hash} {s z : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {l : Fin 4} {i : Fin 3} {p : Pair} {pk : PublicKey} {n : Nat}
  {kg sg : Image} {input : ShrincsGolf.Input size .verify}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList)

def layerCalls (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (p : Pair) (v : Uniform2752.CountScreen.Draw.Entry l.val) :=
  FirstPlain.drawCalls h a w l p v ++ (PairsEnd.pairCalls h a w l v ++
    queryList h (LayerBudget.packet h a w l v).run)

theorem dispatch_calls
    (d : Before (initialState (submission kg sg image) .verify input) input.2.1 a w l s)
    (r : Order.PairAt s p) {v : Uniform2752.CountScreen.Draw.Entry l.val}
    (ok : screen w l (bits h a l p) = some v) :
    ∃ t, After (initialState (submission kg sg image) .verify input) input.2.1 a w l t ∧
      (children h a w l v).inputs t ∧ PrefixCalls h image s t (layerCalls h a w l p v) := by
  have e := enter d r
  obtain ⟨u,fp,one⟩ := FirstPlain.advance_calls e d.records (screen_some.mp ok)
  obtain ⟨y,pe,two⟩ := PairsEnd.pair_calls fp e d.records (d.selectors rfl)
  obtain ⟨t,ld,three⟩ := (LayerBudget.atLeaf_entry pe.atLeaf).leaf_calls pe.records.fixed h
  have same : Leaf.packet s w l (PairsEnd.endpoints h a w l v) =
      LayerBudget.packet h a w l v := by
    obtain ⟨tr,lf,_⟩ := e.data.address l
    rw [Leaf.packet,tr,lf]
    rfl
  rw [same] at three
  exact ⟨t,After.of_leaf rfl d fp pe ld,inputs e d.records.fixed pe ld,
    one.trans (two.trans three)⟩

#print axioms dispatch_calls
end Alias29.U2752.Verifier.Reference
