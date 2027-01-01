import SignLogUpperLimbs2752
import SignLogInstalledUpper2752

/-! See SignLogUpperRead2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached (resultPC)
open Signer.Scan.Attached.Route (Request Fields)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (basePlace rowIndex)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {i : ℕ} {p : Place} {o : MachineState}
variable {A : Word → Prop} {old decoded : MachineState} {b : ℕ}

theorem fields_safe {q : Word} (hq : Signer.Scan.Attached.Route.Fields q) : Safe q := by
  unfold Signer.Scan.Attached.Route.Fields at hq
  rcases hq with h|h|rfl
  · exact .inl ⟨by omega,by intro e; rw [e] at h; exact absurd h (by decide)⟩
  · exact .inl ⟨by omega,by intro e; rw [e] at h; exact absurd h (by decide)⟩
  · unfold Safe
    decide

theorem request_read (req : Request A old decoded (basePlace p l) n b l o)
    (I : Inputs) (h : Hash) :
    ReadsRoot l I h o (InstalledRows.replies (rowIndex l) p h) := by
  intro H t k hit keep lt link
  have fields : OfferWire.FieldsAt t (basePlace p l) :=
    OfferWire.fields req.coords (fun q hq => (keep q (fields_safe hq)).trans (req.fields q hq))
  exact congrArg h (OfferWire.lower fields (root_limbs hit lt link))

theorem request_order (req : Request A old decoded (basePlace p l) n b l o)
    {target : Fin (newCT (parent l).idx)}
    (carry : (o.getMem 0x18f0).toNat = target.val) (size : xs.length ≤ Offers.credit l)
    (build : ∀ u v, LowerFrames.Leaf l (resultPC l) o u → SignerLog.Leaf.Built l h u v →
      ∃ I M, Source l I v ∧ Catalog l I h M ∧ xs <+: (line l M 1).allPairs.map pack) :
    Offers.OrderedAfter h (basePlace p l) l target (InstalledRows.replies (rowIndex l) p h)
      xs o := by
  apply orderedAfter_of_predicts req.base carry size
  intro u v lead built
  obtain ⟨I,M,src,cat,order⟩ := build u v lead built
  obtain ⟨A,pred,start⟩ := cat.start (request_read req I h) order
  exact ⟨I,A,src,pred,start⟩

#print axioms fields_safe
#print axioms request_read
#print axioms request_order
end Alias29.U2752.LogHeap.Logical.Upper
