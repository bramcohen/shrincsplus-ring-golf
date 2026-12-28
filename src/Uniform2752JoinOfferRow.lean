import Uniform2752JoinOfferStep

/-! Execute a row after either a successful child return or a seek
with a saved cursor. Both cases arrive with the same available inputs. -/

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

theorem RootData.execute (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) (mode : ModeZero a s)
    (steps : Steps Signer.image s cycles cycles t) (keep : TopSeek.Kept s t)
    (frame : t.getReg .x4 = w (base 1)) (row : RootHave plan a t out)
    (need : Seen s a 1 (stepAt s 1+1)) : OfferStep a q T f plan s out := by
  have hi : 3 < count a := by cases a <;> decide
  have one : 1 < count a := by omega
  have mem (x : Nat) := TopBatch.read_congr keep.mem x
  have path : Travel a q T f 1 plan plan s t 0 := Travel.quiet saved cov steps keep
  have step : stepAt t 1 = stepAt s 1 := by rw [stepAt,stepAt,mem]
  have len (i : Nat) : delivered t a i = delivered s a i := by rw [delivered,delivered,mem]
  have seen : Seen t a 1 (fieldNat t 0+1) := by
    rw [← (frame_cursor one frame).1,step,Seen,len,len]
    exact need
  have kids : field t 16 = w (base 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [heap_field frame (by decide),mem,z.kids,TopBatch.small (by decide)]
  have l := (path.saved 2 (by decide) (by omega)).state.expose
  have r := (path.saved 3 (by decide) hi).state.expose
  rw [z.left] at l
  rw [z.right] at r
  obtain ⟨u,n,run,res⟩ := JoinPick.root_row (LowerFrames.site a)
    (by rw [frame];exact heap_span (by decide)) (path.mode mode).mode
    (by rw [kids];exact l.available (by omega) seen.1)
    (by rw [kids];exact r.available hi seen.2) row
  apply OfferStep.prepend path step
  rcases res with ⟨pc,upd,st⟩ | ⟨cur,p,nz,pc,upd,pair,st⟩
  · obtain ⟨travel,pos,off,old⟩ := root_write path.saved path.covered one frame run upd
      (by simpa using seen)
    refine ⟨plan,u,0,travel,.inr ⟨⟨old.trans ((mem _).trans z.kids),z.left,z.right⟩,
      .inl ⟨⟨pc,upd.frame.trans frame⟩,?_,?_⟩⟩⟩
    · rw [pos,(frame_cursor one frame).1]
    · rw [Offers,pos,off];exact st
  · obtain ⟨travel,pos,off,old⟩ := root_write path.saved path.covered one frame run upd
      (by rw [if_neg nz];exact seen)
    have data : RootData plan a u := ⟨old.trans ((mem _).trans z.kids),z.left,z.right⟩
    have next : Offers plan a u (out ++ [p]) := by rw [Offers,pos,off];exact st
    obtain ⟨x,y⟩ := data.issued travel.saved travel.covered next pair
    exact ⟨plan,u,0,travel,.inr ⟨data,.inr ⟨pc,upd.frame.trans frame,x,y,p,next⟩⟩⟩

#print axioms RootData.execute
end
end Alias29.U2752.JoinSweep
