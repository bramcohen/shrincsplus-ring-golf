import SignLogHeapFrameRun2752
import SignLogHeapRootSupply2752

/-!
The named input `FramedRuns` of `SignLogHeapSearchOffer2752`, proved from the run-level frame
`search_det_frame` of `SignLogHeapFrameRun2752` with `Inv` always true (`books_true`).

* `seg_post`: a fixed segment ending at `Eq t` ends at `· = t`.
* `framed_runs`: `FramedRuns l I h` for every layer, inputs and hash. The three saved words come
  from `HeadFrame.saved`, the `Safe` frame and the pad word from `StepFrame`, the span from its
  fixed segment with the stopped prefix of length `k ≤ d`, and `d` is the ledger difference.
* `result`: the offer loop from the stage entry reaches `Offers.ResultAt` given only `Fits l`.

No hypotheses beyond those of `search_det_frame` and `result_root`; `Fits l` is proved for
`ht0` and `ht1` (`fits_ht0`, `fits_ht1`) and is the remaining input at `ht2`.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (resumePC)
open Signer.Scan.Attached.Route.LowerCall (Environment)
open Uniform2752.Digest (Place)
open SignerLog.Scan.Offers (pad ResultAt FramedResultAt offerCalls)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : Layer} {s : MachineState} {h : Hash} {p : Place}

theorem seg_post {t u : MachineState} {B d : ℕ}
    (seg : FixedSegment SignerLog.image h (Eq t) u B d) :
    FixedSegment SignerLog.image h (fun w => w = t) u B d := by
  have := seg.bind (b' := 0) (o' := 0) (final := fun w => w = t)
    (fun w e => FixedSegment.next e.symm)
  simpa using this

theorem framed_runs_with_permissions (l : Layer) (I : Inputs) (h : Hash) {allowed : Query → Prop}
    (trail_allowed : ∀ c n, ∀ q ∈ trail l I h c n, allowed q) : FramedRuns l I h allowed := by
  intro H s at0 sh
  obtain ⟨n,t,k,dn,mn,o,_,pre,tr,⟨hf,pres,pd,_,seg⟩,b⟩ :=
    search_det_frame (Inv := fun _ _ => True) (L := ledger0) (books_true l) h at0 trivial sh
  obtain ⟨w0,w8,w10⟩ := hf.saved
  have z : ledger0.steps = 0 := rfl
  refine ⟨n,t,_,dn,mn,o,⟨w0,w8,w10,pres,pd,⟨seg_post seg,k,_,pre,tr,?_,trail_allowed _ _⟩⟩,?_⟩
  · rw [z] at b ⊢
    omega
  · rw [z]
    omega

theorem framed_runs (l : Layer) (I : Inputs) (h : Hash) : FramedRuns l I h :=
  framed_runs_with_permissions l I h (fun _ _ _ _ => trivial)

theorem result_with_permissions {allowed : Query → Prop}
    (trail_allowed : ∀ c n, ∀ q ∈ trail l (inputsOf l s) h c n, allowed q)
    (offer_allowed : ∀ u, ∀ q ∈ offerCalls l u, allowed q)
    (fits : Fits l) (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) : FramedResultAt h p l s allowed :=
  result_root_with_permissions (framed_runs_with_permissions l _ h trail_allowed)
    fits offer_allowed pc env zero

theorem result_with_frame (fits : Fits l) (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) : FramedResultAt h p l s :=
  result_root_with_frame (framed_runs l _ h) fits pc env zero

theorem result (fits : Fits l) (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) : ResultAt h p l s :=
  (result_with_frame (p := p) fits pc env zero).toResultAt

theorem result_ht0 {s : MachineState} (pc : s.pc = resumePC .ht0) (env : Environment .ht0 s)
    (zero : pad s = 0) : ResultAt h p .ht0 s :=
  result fits_ht0 pc env zero

theorem result_ht1 {s : MachineState} (pc : s.pc = resumePC .ht1) (env : Environment .ht1 s)
    (zero : pad s = 0) : ResultAt h p .ht1 s :=
  result fits_ht1 pc env zero

#print axioms result_with_frame
#print axioms result_with_permissions

end Alias29.U2752.LogHeap.Logical.Traverse
