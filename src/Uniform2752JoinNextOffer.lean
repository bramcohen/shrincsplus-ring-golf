import Uniform2752JoinOfferBack

/-! Run the root until the next offer or handoff to batch. A row
without a match strictly advances the 32-bit STEP counter. -/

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
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

variable {out : List Pair}

theorem RootData.once (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (mode : ModeZero a s) (st : Offers plan a s out)
    (pc : AtSeek s a 1) (children : Deeper a q T f 1) :
    OfferStep a q T f plan s out := by
  have hi : 3 < count a := by cases a <;> decide
  have frame := pc.2
  have kids : field s 16 = w (base (2*1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [heap_field frame (by decide),z.kids,TopBatch.small (by decide)]
  obtain ⟨step,cur⟩ := frame_cursor (a := a) (by omega : 1 < count a) frame
  have drawn := (pick_frames (j := 1) kids step.symm).1
  have dx := ((saved 2 (by decide) (by omega)).state.expose.available
    (n := 0) (by omega) (Nat.zero_le _)).base
  have py := ((saved 3 (by decide) hi).state.expose.available
    (n := 0) hi (Nat.zero_le _)).base
  have other : (TopSeek.first s (TopSeek.other s)).toNat =
      JoinPick.partner (plan.child 2) (plan.child 3) (fieldNat s 0) := by
    rw [(JoinPick.sides s).2,kids,next_frame,JoinPick.partner]
    split
    · exact py
    · exact dx
  have parked := st
  rw [Offers,JoinPick.RootCursor,step,cur,← other] at parked
  have root : TopSeek.root s = true := by rw [TopSeek.root,frame,mode.root];rfl
  obtain ⟨t,k,path,keep,choice⟩ := JoinPick.lazy_open (LowerFrames.site a) pc.1
    (by rw [frame];exact heap_span (by decide)) (.inl root)
    (by rw [TopSeek.batch,mode.mode];rfl) parked
  rcases choice with ⟨off,here,child⟩ | ⟨live,here,row⟩
  · exact z.descend saved cov mode st children (cur.trans off) path keep ⟨here,child.trans drawn⟩
  · have seen := cov 1 le_rfl hi
    rw [drawsAt,cur,if_neg live] at seen
    exact z.execute saved cov mode path keep (here.trans frame) row seen

def RootResult (a : Layer) (p : Plan) (s : MachineState) (xs : List Pair) :=
  (AtFull s a ∧ RootData p a s ∧ cursorAt s 1 = 0 ∧ Offers p a s xs) ∨ (RootData p a s ∧
    s.pc = loc (seekPC a) (LowerSeek.matchedIndex (seekPC a)) ∧
    s.getReg .x4 = w (base 1) ∧ Issued s a 2 (s.getReg .x17) ∧
    Issued s a 3 (s.getReg .x18) ∧ ∃ x, Offers p a s (xs ++ [x]))

theorem RootData.next (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (mode : ModeZero a s) (st : Offers plan a s out)
    (pc : AtSeek s a 1) (children : Deeper a q T f 1) :
    ∃ p t n, Travel a q T f 1 plan p s t n ∧ RootResult a p t out := by
  have bound : stepAt s 1 < 2^32 := (s.getWord32 (w (base 1+24))).isLt
  generalize eq : 2^32-stepAt s 1 = fuel
  induction fuel generalizing plan s with
  | zero => omega
  | succ k ih =>
    obtain ⟨p,t,n,path,stop | ⟨data,miss | hit⟩⟩ := z.once saved cov mode st pc children
    · exact ⟨p,t,n,path,.inl stop⟩
    · obtain ⟨back,step,more⟩ := miss
      have lim : stepAt t 1 < 2^32 := (t.getWord32 (w (base 1+24))).isLt
      obtain ⟨v,u,m,rest,done⟩ := ih data path.saved path.covered (path.mode mode) more back lim
        (by omega)
      exact ⟨v,u,_,path.trans rest,done⟩
    · exact ⟨p,t,n,path,.inr ⟨data,hit⟩⟩

#print axioms RootData.once
#print axioms RootData.next
end
end Alias29.U2752.JoinSweep
