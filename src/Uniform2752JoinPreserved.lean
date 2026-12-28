import Uniform2752JoinLowerPiece

/-! Retain the lower execution frame in the paid postcondition.
The salt consumer needs only a subinterval and the two salt words. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice budget : Nat}

theorem Preserved.salt_fields (keep : Preserved s t) :
    (∀ x : Word, 0x70d80 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x) ∧
    t.getMem 0x70000 = s.getMem 0x70000 ∧ t.getMem 0x70008 = s.getMem 0x70008 :=
  ⟨fun x lo hi => keep x (by unfold Safe;omega),keep _ (by unfold Safe;decide),keep _ (by unfold Safe;decide)⟩

theorem clean_piece_preserved (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v T f) leafPrice)
    (clean : CleanHeap l q T f)
    (fits : leafPrice + producerLimit l + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s budget := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨t,k,w,le,report,keep⟩ := clean_run req ok counts leaves clean
  obtain ⟨o,path⟩ := w.piece (post := fun t => Report A p l s t ∧ Preserved s t)
    ⟨report,keep⟩
  exact ⟨o,path.weaken (le.trans fits) le_rfl⟩

/-- The postcondition unfolds the Span and SameSalt fields of SaltCalls. -/
theorem clean_piece_salt (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v T f) leafPrice)
    (clean : CleanHeap l q T f)
    (fits : leafPrice + producerLimit l + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧
      (t.getReg .x10 = 1 →
        (∀ x : Word, 0x70d80 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x) ∧
        t.getMem 0x70000 = s.getMem 0x70000 ∧ t.getMem 0x70008 = s.getMem 0x70008)) s budget := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨t,k,w,le,report,keep⟩ := clean_run req ok counts leaves clean
  obtain ⟨o,path⟩ := w.piece (post := fun t => Report A p l s t ∧
    (t.getReg .x10 = 1 →
      (∀ x : Word, 0x70d80 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x) ∧
      t.getMem 0x70000 = s.getMem 0x70000 ∧ t.getMem 0x70008 = s.getMem 0x70008))
    ⟨report,fun _ => keep.salt_fields⟩
  exact ⟨o,path.weaken (le.trans fits) le_rfl⟩

#print axioms clean_piece_preserved
#print axioms clean_piece_salt
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
