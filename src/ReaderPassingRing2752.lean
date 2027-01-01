import ReaderPassingSibling2752

/-! Requests in execution order from the first mate to the owner pair.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
variable {s : MachineState} {i : Nat}
theorem Entry.calls (f : Entry s i) (h : Hash) :
    ∃ u, Done h s u i ∧ PrefixCalls h image s u [request s i] := by
  obtain ⟨t,p,c⟩ := f.prepare
  obtain ⟨u,q,r⟩ := c.reply (h (request s i))
  have tail : FixedSegment image h (Eq u) t 1 12 := by
    have one : (hashInput t).blocks = 1 := by rw [c.query]; rfl
    rw [← one,← Nat.add_zero (hashInput t).blocks]
    refine .hash c.op c.ports.mode c.valid ?_
    rw [c.query]
    exact .steps q (.next rfl)
  have call := hash_calls h c.op c.ports.mode c.valid
  rw [c.query] at call
  refine ⟨u,⟨r,?_,fun fuel => ?_⟩,(steps_calls h p).trans (call.trans (steps_calls h q))⟩
  · rw [show 44+extra i = 32+extra i+12 by omega]
    exact .steps p tail
  · rw [show fuel+(42+extra i) = fuel+9+1+(32+extra i) by omega,
      p.execute,evalWithAnswerFn_map,evaluated_hash_step h (fuel+9) c.op c.ports.mode c.valid,
      c.query,q.execute,evalWithAnswerFn_map,Execution.charge_charge,Execution.charge_charge]
    rw [show 174+extra i = 32+extra i+(130+12) by omega]
    rfl
#print axioms Entry.calls
end Alias29.U2752.Verifier.RingPair
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

variable {a : Accepted} {s t u v : MachineState} {h : Hash} {i j n m : Nat} {w : Word} {d : Inputs} {x : Node} {p : Node × Node}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
private theorem calls_bridge (f : Known a d s) (e : RingPair.Entry s i)
    (r : RingPair.Done h s t i) (order : children s = p) :
    Unary.Front t d.header (ownBase a i) (t.getReg .x24) (rowCap i)
      (Unary.decode (h (request a d i p)) 131) ∧
    (ownBase a i).toNat + 256 * rowCap i ≤ (t.getReg .x24).toNat := by
  have hi := e.bound
  have pos := f.rows i (by omega)
  have deg : RingPair.cap (RingPair.row s i) = rowCap i := pos.degree
  have b : RingPair.base i (RingPair.row s i) = ownBase a i := own_base pos hi
  have col : (RingPair.column (RingPair.row s i)).toNat < 2049 := (lt_min_iff.mp pos.own_lt).2
  have reg := r.ready e (by rw [deg]; exact positive i)
  obtain ⟨y,lim⟩ := f.limit
  have bound := r.below e col lim
  rw [r.start,b,deg] at bound
  have hd := (r.mem _ (by decide)).trans f.head
  have node := r.value
  rw [f.pair_request hi order] at node
  refine ⟨⟨?_,⟨r.ports.mode,r.ports.input,r.ports.len,r.ports.output,hd,r.ports.pad⟩,
    ⟨congrArg RingPair.Label.lo node,congrArg RingPair.Label.mid node,
      congrArg RingPair.Label.hi node⟩,r.ports.radix,rfl,r.start.trans b,?_⟩,bound.le⟩
  · exact r.pc.trans (if_pos (positive i)).symm
  · rw [reg.2.1,b,deg]; rfl


def mateCalls (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) :=
  Unary.ordinaryCalls h d.header (otherBase a i) (value a i) (d.mark i)

def activeCalls (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) (p : Node × Node) :=
  request a d i p :: Unary.ordinaryCalls h d.header (ownBase a i) (rowCap i)
    (Unary.decode (h (request a d i p)) 131)

def rowCalls (h : Hash) (a : Accepted) (d : Inputs) : Nat → Node → List Query
  | 0, _ => mateCalls h a d 0
  | i+1, x =>
    let z := ordered h a d (i+1) x
    mateCalls h a d (i+1) ++ (activeCalls h a d i z ++ rowCalls h a d i (parent h a d i z))

theorem Ready.mate_calls (f : Ready a d s i x) (hi : i < 46) (h : Hash) :
    ∃ t, PrefixCalls h image s t (mateCalls h a d i) ∧ Keep s t ∧
      RingSibling.Next t i ∧ RingSibling.Ports t ∧ children t = ordered h a d i x := by
  obtain ⟨t,r,seg⟩ := RingSibling.row_calls h f.pc f.ptr hi f.ports
  have pos := f.rows i hi
  have digit : RingSibling.digit (s.getMem (slot i)) = value a i := pos.value
  rw [other_base pos hi,digit,f.head,f.marks i hi] at seg
  exact ⟨t,seg,Keep.sibling r,r.next,r.ports,f.arrange hi r⟩

theorem Known.active_calls (f : Known a d s) (hi : i < 45) (next : RingSibling.Next s (i+1))
    (ports : RingSibling.Ports s) (order : children s = p) (h : Hash) :
    ∃ v, PrefixCalls h image s v (activeCalls h a d i p) ∧ Keep s v ∧
      Ready a d v i (parent h a d i p) := by
  obtain ⟨pc,ptr⟩ := next.pair
  have e : RingPair.Entry s i :=
    ⟨pc,hi,ptr.row,ptr.index,ports.radix,ports.mode,ports.source,ports.count,ports.dest,ports.pad⟩
  obtain ⟨t,r,call⟩ := e.calls h
  rw [f.pair_request hi order] at call
  obtain ⟨front,below⟩ := calls_bridge f e r order
  obtain ⟨v,u,z,k⟩ := front.ordinary_calls below h
  have keep := (Keep.pair r).trans (Keep.unary k)
  refine ⟨v,call.trans u,keep,f.keep keep,z.pc.trans (if_neg (by decide)),
    ⟨?_,?_,?_⟩,⟨z.normal,z.ports.mode,z.ports.input,z.ports.len,z.ports.output,z.ports.pad⟩,
    owner_eq z.node⟩
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.row)
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.index)
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.sibling)

theorem row_calls (f : Ready a d s i x) (hi : i < 46) (h : Hash) :
    ∃ t, PrefixCalls h image s t (rowCalls h a d i x) ∧ Keep s t ∧
      RingSibling.Next t 0 ∧ RingSibling.Ports t ∧ children t = descend h a d i x := by
  induction i generalizing s x with
  | zero => exact f.mate_calls hi h
  | succ i ih =>
    obtain ⟨u,side,frame,next,ports,order⟩ := f.mate_calls hi h
    obtain ⟨v,active,kept,r⟩ := (f.toKnown.keep frame).active_calls (by omega) next ports order h
    obtain ⟨t,tail,last,exit,out,labels⟩ := ih r (by omega)
    exact ⟨t,side.trans (active.trans tail),(frame.trans kept).trans last,exit,out,labels⟩

#print axioms Ready.mate_calls
#print axioms Known.active_calls
#print axioms row_calls
end Alias29.U2752.Verifier.RingWalk
