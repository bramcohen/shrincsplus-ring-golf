import Uniform2752JoinOfferRow

/-! On a successful request the child has returned to PC 18. Its
parent is the root, whose prefix and frame survived the nested call. -/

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

theorem RootData.back (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (mode : ModeZero a s) (st : Offers plan a s out)
    (off : cursorAt s 1 = 0) (need : Seen s a 1 (stepAt s 1+1))
    (pc : s.pc = loc (seekPC a) 18)
    (frame : s.getReg .x4 = w (base (requestIndex 1 (stepAt s 1)))) :
    OfferStep a q T f plan s out := by
  have hi : 3 < count a := by cases a <;> decide
  have dx := (saved 2 (by decide) (by omega)).state.expose.size
  have py := (saved 3 (by decide) hi).state.expose.size
  have child := (saved (requestIndex 1 (stepAt s 1)) (by unfold requestIndex;omega)
    (by unfold requestIndex;omega)).state.expose.parent
  rw [show requestIndex 1 (stepAt s 1)/2 = 1 by unfold requestIndex;omega] at child
  unfold Offers JoinPick.RootCursor at st
  rw [off] at st
  obtain ⟨t,path,keep,reg,row⟩ := lazy_return (j := 1) (a := stepAt s 1) (LowerFrames.site a) pc
    (by decide) frame child z.kids rfl st (need.1.trans dx) (need.2.trans py)
  exact z.execute saved cov mode path keep reg row need

theorem RootData.descend (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (mode : ModeZero a s) (st : Offers plan a s out)
    (children : Deeper a q T f 1) (off : cursorAt s 1 = 0)
    (path : Steps Signer.image s cycles cycles t) (keep : TopSeek.Kept s t)
    (here : AtSeek t a (requestIndex 1 (stepAt s 1))) :
    OfferStep a q T f plan s out := by
  have hi : 3 < count a := by cases a <;> decide
  obtain ⟨p,u,n,run,result⟩ :=
    ask saved cov mode le_rfl hi children off path keep here
  obtain ⟨_,pos,cur⟩ := run.before (by omega) (by decide : 1 < 1+1)
  have zero := cur.trans off
  have data : RootData p a u := by
    refine ⟨?_,by rw [run.label,z.left],by rw [run.label,z.right]⟩
    exact (run.earlier _ (by decide) (by decide) (by constructor <;> decide)).trans z.kids
  have next : Offers p a u out := by
    rw [Offers,run.child,pos,zero,← off]
    exact st
  rcases result with stop | ⟨_,_,_,need,back,addr⟩
  · exact ⟨p,u,n,run.lower (by decide),.inl ⟨stop,data,zero,next⟩⟩
  exact OfferStep.prepend (run.lower (by decide)) pos
    (data.back run.saved run.covered (run.mode mode) next zero need back addr)

#print axioms RootData.back
#print axioms RootData.descend
end
end Alias29.U2752.JoinSweep
