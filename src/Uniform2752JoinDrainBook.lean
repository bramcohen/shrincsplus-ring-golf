import Uniform2752JoinDrainTape
import Uniform2752JoinDrainBits

/-! Identify both completed arrays and the tails at the two RV64 cursors. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

local instance bookEq : DecidableEq Uniform2752.JoinPackets.Body := Classical.typeDecidableEq _
open JoinSweep (Saved buffer)
open LowerFrames (modulus)

structure Book (l : Layer) (a : Plan) (d : MachineState) : Prop where
  ldata : JoinSweep.Saved l 2 d (modulus l 1) (a.child 2)
  rdata : JoinSweep.Saved l 3 d (modulus l 1) (a.child 3)

def Rows (d : MachineState) (a : Plan) (pos : Word) (xs : List Nat) :=
  Tape d (a.child 2).start pos.toNat (leftEnd d).toNat xs ∧ xs ⊆ vector (a.child 2)

def Cols (d : MachineState) (a : Plan) (pos : Word) (ys : List Nat) :=
  Tape d (a.child 3).start pos.toNat (rightEnd d).toNat ys ∧ ys ⊆ vector (a.child 3)

theorem Book.rows (v : Book l a d) : Rows d a (left d) (vector (a.child 2)) := by
  have leftEq : (left d).toNat = buffer l 2 := by
    change (TopCombine.read d (w (LowerFrames.base 2+48))).toNat = _
    rw [TopBatch.word_read,JoinAction.word_val,v.ldata.result.out]
  have stop : (leftEnd d).toNat = buffer l 2 + 4*(a.child 2).batch.length := by
    change (TopCombine.read d (w (LowerFrames.base 2+52))).toNat = _
    rw [TopBatch.word_read,JoinAction.word_val,v.ldata.result.used]
  refine ⟨⟨?_,?_⟩,List.Subset.refl _⟩
  · rw [leftEq,stop,vector];unfold Uniform2752.JoinStore.refs;rw [List.length_map]
  · rw [leftEq]; exact v.ldata.result.produced.output.data

theorem Book.cols (v : Book l a d) : Cols d a (right d) (vector (a.child 3)) := by
  have rightEq : (right d).toNat = buffer l 3 := by
    change (TopCombine.read d (w (LowerFrames.base 3+48))).toNat = _
    rw [TopBatch.word_read,JoinAction.word_val,v.rdata.result.out]
  have stop : (rightEnd d).toNat = buffer l 3 + 4*(a.child 3).batch.length := by
    change (TopCombine.read d (w (LowerFrames.base 3+52))).toNat = _
    rw [TopBatch.word_read,JoinAction.word_val,v.rdata.result.used]
  refine ⟨⟨?_,?_⟩,List.Subset.refl _⟩
  · rw [rightEq,stop,vector];unfold Uniform2752.JoinStore.refs;rw [List.length_map]
  · rw [rightEq]; exact v.rdata.result.produced.output.data

theorem Rows.next {b c : Word} (r : Rows d a b (x::xs)) (eq : c.toNat = b.toNat+4) :
    Rows d a c xs := by
  refine ⟨⟨?_,by rw [eq];exact r.1.2.2⟩,fun _ hm => r.2 (List.mem_cons_of_mem _ hm)⟩
  rw [r.1.1,eq,List.length_cons];omega

theorem Cols.next {b c : Word} (r : Cols d a b (y::ys)) (eq : c.toNat = b.toNat+4) :
    Cols d a c ys := by
  refine ⟨⟨?_,by rw [eq];exact r.1.2.2⟩,fun _ hm => r.2 (List.mem_cons_of_mem _ hm)⟩
  rw [r.1.1,eq,List.length_cons];omega


theorem Book.skip (v : Book l a d) (col : Column d u)
    (lx : (u.getReg .x17).toNat = (a.child 2).start+32*x)
    (ry : (u.getReg .x18).toNat = (a.child 3).start+32*y) :
    OwnerBatch.skipped u = true ↔ Uniform2752.JoinOffers.fresh (stepAt d 1) (x,y) = false := by
  rw [OwnerBatch.skipped_iff (l := x) (r := y)
    (by rw [start_left col,v.ldata.result.start]; exact lx)
    (by rw [start_right col,v.rdata.result.start]; exact ry),round_eq col]
  simp [Uniform2752.JoinOffers.fresh]

theorem Book.same (v : Book l a d) (i : x ∈ vector (a.child 2))
    (j : y ∈ vector (a.child 3)) (col : Column d s)
    (lx : pointed s .x29 = w ((a.child 2).start+32*x))
    (ry : pointed s .x31 = w ((a.child 3).start+32*y))
    (e : Entry (pointed s .x29)) (f : Entry (pointed s .x31)) :
    TopCombine.label s .x29 = TopCombine.label s .x31 ↔ rootTest a l (x,y) = true := by
  rw [lx] at e
  rw [ry] at f
  rw [← BitVec.toNat_inj,label_eq col.heap e lx,label_eq col.heap f ry,
    read_label v.ldata i,read_label v.rdata j]
  simp [rootTest,Uniform2752.JoinRoot.test,Uniform2752.JoinClean.agree]

#print axioms Book.rows
#print axioms Book.cols

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
