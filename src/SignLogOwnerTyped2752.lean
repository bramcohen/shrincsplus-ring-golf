import SignLogOwnerReturn2752
import SignOwnerReturned

/-! Reconstruct the owner return from pre-callback memory, with no
assumption on the status of the later pack call. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (Tree Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open PathWire (profile owner ownerStart ownerRow observed Linked Header MenuLinks ZeroPads)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t d old : MachineState} {p : Place} {a : BitVec 256}
  {h : Tree} {hash : Hash} {r : ℕ} {ps : Lower.Pairs}

namespace OwnerCodec

theorem typed_walk (entry : Returned (owner (PathWire.profile p)) r (ownerStart (PathWire.profile p)) ps s)
    (prior : Earlier p s)
    (bound : ∀ i x, prior.Source r ps i x → HT3.value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads s) (ready : Reveal.Opening.Ready (tip r ps s))
    (prof : s.getMem 0x1900 = HT3.word (PathWire.profile p).val)
    {head : Head} (common : head.agrees r ps s) : Typed s := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  obtain ⟨path,spec⟩ := (prior.complete out).triples bound (pads out z)
  have tail (i : Fin 36) : (pathField (owner (PathWire.profile p)) r ps s (144+i.val)).toNat =
      (path i).val := by
    rw [← afterPath out (PathWire.total _) (by omega)]
    exact (spec i).1
  exact ⟨_,_,_,_,_,head.attach path,entry,PathWire.total _,ready,prof,Head.join common tail⟩

end OwnerCodec

namespace Attached.Route.Records
open OwnerCodec (tip)
local notation "picked" => ownerRow a (profile p)
local notation "pairs" => observed (profile p) picked s

theorem typed_return (f : Records p a old d s)
    (caller : h.link = (Route.height p).link) (done : Done h s t (hash (query s)))
    (selected : t.getReg .x10 = 1) (pair : Pair (regs s)) (header : Header s)
    (links : Linked (profile p) picked s) (menu : MenuLinks (tip picked pairs s))
    (small : f.Bounded) (z : ZeroPads old)
    (ok : OwnerFinish.Ranges (OwnerFinish.input picked pairs s (hash (query s)))) :
    Typed t := by
  rw [caller_iff.mp caller] at done
  obtain ⟨hit,good⟩ := done.selected_iff.mp selected
  have back := OwnerFinish.returned done hit good (f.owner_route header pair links)
  obtain ⟨valid,sep⟩ := menu.opening header links pair
  have drawn := (OwnerFinish.selected done hit good).2
  have ready := OwnerFinish.ready done drawn valid
  have common := OwnerFinish.head_agrees done drawn valid sep ok.winning
  let g := f.callback done
  apply OwnerCodec.typed_walk back g.prior.earlier _ (g.pads.zero z) ready g.number common
  intro i x hx
  exact f.bounded_iff.mp small i x
    ((f.source_callback done back.trail (links.separated pair) i x).mp hx)

#print axioms typed_return
#print axioms OwnerCodec.typed_walk
end Attached.Route.Records
end Alias29.U2752.Signer.Scan
