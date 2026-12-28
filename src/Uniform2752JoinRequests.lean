import Uniform2752JoinInnerOnce
import Uniform2752JoinTipRun

/-! Nonroot lazy requests from arbitrary covered snapshots. The
machine returns one new cell or reaches full somewhere below the root.
No assumptions about intermediate states or callback decisions. -/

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

theorem one_request (hl : T.layer = Tip.JoinTip.layer a)
    (lo : 2 ≤ j) (hi : j < count a) (children : Deeper a q T f j)
    (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (mode : ModeZero a s) (pc : AtSeek s a j) : Once a q T f j plan s := by
  have state := (saved j lo hi).state
  have full := at_capacity state hi pc
  cases space : TopSeek.full s with
  | true => exact full_once saved cov mode lo hi pc space
  | false =>
    have free : delivered s a j < capacity a j := by
      have size := state.expose.size.trans state.expose.bound
      have ne : delivered s a j ≠ capacity a j := by intro eq;rw [full.mpr eq] at space;contradiction
      omega
    cases state with
    | @tip n x shape h le childEq label price cut frame early triple data =>
      have lt : n < capacity a j := by rw [delivered,frame.last] at free;omega
      obtain ⟨t,path,back,st,changed⟩ := tip_run saved hl shape h lo cut hi lt childEq label
        price frame triple data pc.1 ⟨pc.2,mode.root,mode.ports⟩ mode.mode
      exact ⟨_,t,_,Travel.write hi path st changed cov (by intro;omega),
        .inl (.inr ⟨back,st.frame.trans pc.2,changed.length⟩)⟩
    | inner _ _ _ _ high _ _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨z⟩ := unpack_inner saved lo high
      exact inner_once z saved cov mode pc children free space

theorem requests (hl : T.layer = Tip.JoinTip.layer a)
    (lo : 2 ≤ j) (hi : j < count a) : Request a q T f j :=
  request_tree (fun _ low high deeper => one_request hl low high deeper) lo hi

#print axioms requests
end
end Alias29.U2752.JoinSweep
