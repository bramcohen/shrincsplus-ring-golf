import VerifierRingWalkSibling

/-! The pair on an ordinary row feeds a positive number of unary
calls. The comparison with the guard limit is always strict. -/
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

theorem owner_eq (n : Unary.Value s x) : owner s = x := by
  change Unary.Node.mk (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) = _
  rw [n.lo,n.mid,n.high]

theorem Known.pair_serial (f : Known a d s) (hi : i < 45) :
    RingPair.serial s i = serial a d i := by
  have pos := f.rows i (by omega)
  have deg : RingPair.cap (RingPair.row s i) = rowCap i := pos.degree
  have b : RingPair.base i (RingPair.row s i) = ownBase a i := own_base pos hi
  simp only [RingPair.serial,RingPair.lane,serial,Unary.tag,deg,b,f.nonce]

theorem Known.pair_request (f : Known a d s) (hi : i < 45) (order : children s = p) :
    RingPair.request s i = request a d i p := by
  rw [← order,RingPair.request,RingPair.packet,f.head,f.pair_serial hi]
  rfl

private theorem bridge (f : Known a d s) (e : RingPair.Entry s i)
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

theorem Known.pair (f : Known a d s) (hi : i < 45) (next : RingSibling.Next s (i+1))
    (ports : RingSibling.Ports s) (order : children s = p) (h : Hash) :
    ∃ v, Run h s v (pairSteps i) (1+rowCap i) ∧ Keep s v ∧
      Ready a d v i (parent h a d i p) := by
  obtain ⟨pc,ptr⟩ := next.pair
  have e : RingPair.Entry s i :=
    ⟨pc,hi,ptr.row,ptr.index,ports.radix,ports.mode,ports.source,ports.count,ports.dest,ports.pad⟩
  obtain ⟨t,r⟩ := e.execute h
  obtain ⟨front,below⟩ := bridge f e r order
  obtain ⟨v,u,z,k⟩ := front.below below h
  have keep := (Keep.pair r).trans (Keep.unary k)
  refine ⟨v,join (pair_run r) (unary_run u),keep,f.keep keep,z.pc.trans (if_neg (by decide)),
    ⟨?_,?_,?_⟩,⟨z.normal,z.ports.mode,z.ports.input,z.ports.len,z.ports.output,z.ports.pad⟩,
    owner_eq z.node⟩
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.row)
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.index)
  · exact (k.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ptr.sibling)

end Alias29.U2752.Verifier.RingWalk
