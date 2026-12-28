import SignLowerPick
import Uniform2752JoinRequests
import Uniform2752JoinTimed

/-! Before recovery, a stored pair must point into the already issued
part of each child. Derive the two indices from the time of emission
and use uniqueness of physical references to identify the words. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinLoop (fieldNat)
open JoinRecover (Child PairAt)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

def Issued (s : MachineState) (a : Layer) (j : Nat) (x : Word) :=
  ∃ i < delivered s a j, x = w (start a j+32*i)

variable {plan : Plan} {a : Layer} {q : Hash} {s : MachineState}
  {T : Tree} {f : Tree.Prepare} {j m : Nat} {c : Child} {x y : Word}

theorem Issued.valid (h : Issued s a j x) (hi : j < count a)
    (data : Exposed s a j m c) : Signer.Scan.Lower.Cell x ∧ 0xc0000 ≤ x.toNat := by
  obtain ⟨i,lt,rfl⟩ := h
  have := data.size.trans data.bound
  have lo : 0xc0000 ≤ start a j := (LowerFrames.list_span hi.le).1
  have al := start_align hi
  have bound := room hi
  unfold buffer at bound
  rw [Signer.Scan.Lower.Cell,TopBatch.small (by omega)]
  omega

theorem Exposed.address (h : Exposed s a j m c) (hi : j < count a)
    {i : Nat} (lt : i < delivered s a j) : (w (start a j+32*i)).toNat = c.start+32*i := by
  have := h.size.trans h.bound
  have bound := room hi
  unfold buffer at bound
  rw [h.slot,TopBatch.small (by omega)]

theorem issued_pair {l r : Child} {p : Pair}
    (left : Exposed s a (2*j) m l) (right : Exposed s a (2*j+1) m r)
    (high : 2*j+1 < count a) (seen : Seen s a j (drawsAt s j))
    (early : Uniform2752.JoinReuse.time p < drawsAt s j)
    (pair : PairAt l r (JoinPick.body l r p) x y) :
    Issued s a (2*j) x ∧ Issued s a (2*j+1) y := by
  obtain ⟨i,k⟩ := p
  unfold Uniform2752.JoinReuse.time at early
  change max (2*i) (2*k+1) < _ at early
  obtain ⟨lo,hi⟩ := seen
  have il : i < delivered s a (2*j) := by omega
  have kr : k < delivered s a (2*j+1) := by omega
  have rep := JoinPick.physical (il.trans_le left.size) (kr.trans_le right.size)
    (left.address (by omega) il) (right.address high kr)
  obtain ⟨px,py⟩ := (JoinRecover.pair_eq pair rep).mpr rfl
  exact ⟨⟨i,il,px⟩,⟨k,kr,py⟩⟩

private theorem wide (b : BitVec 32) : b.zeroExtend 64 = w b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),w,BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem Issued.children (slot : Issued s a j x) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (lo : 1 < j) (high : 2*j+1 < count a) :
    Issued s a (2*j) (Signer.Scan.Lower.children s x).1 ∧ Issued s a (2*j+1) (Signer.Scan.Lower.children s x).2 := by
  obtain ⟨z⟩ := unpack_inner saved lo high
  obtain ⟨i,lt,rfl⟩ := slot
  rw [z.size] at lt
  have time := Uniform2752.JoinState.Frame.emitted z.parked.cursor (List.getElem_mem lt)
  have pair := z.parked.data.links i (by rw [List.length_map];exact lt)
  rw [List.getElem_map] at pair
  have left := (saved (2*j) (by omega) (by omega)).state.expose
  have right := (saved (2*j+1) (by omega) high).state.expose
  rw [z.left,z.lm] at left
  rw [z.right,z.rm] at right
  dsimp only [Signer.Scan.Lower.children]
  rw [wide,wide]
  exact issued_pair left right high (cov j (by omega) high) time pair

#print axioms Issued.children
end
end Alias29.U2752.JoinSweep
