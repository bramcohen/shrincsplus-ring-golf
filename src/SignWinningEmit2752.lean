import SignSaltVisits

/-! Produce an Emitted witness at the exact winning offer. Neither
the screen verdict nor the winning HASH answer is a premise. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (owner ownerRow observed Linked Header MenuLinks ZeroPads)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s u t root old d : MachineState} {p : Place} {a : BitVec 256}
  {h : Tree} {q : Hash} {k b : Nat}

local notation "picked" => ownerRow a (PathWire.profile p)
local notation "pairs" => observed (PathWire.profile p) picked u

/-- Only the path, links and source ranges in pre-callback memory. -/
structure PackInputs (f : Attached.Route.Records p a old d u) : Prop where
  links : Linked (PathWire.profile p) picked u
  menu : MenuLinks (tip picked pairs u)
  small : f.Bounded
  zero : ZeroPads old
  sources : OwnerFinish.SourceBounds (PathWire.profile p) (tip picked pairs u)

theorem Winner.ready (w : Winner h q root u t k)
    (caller : h.link = (Attached.Route.height p).link) :
    OwnerFinish.Offer (owner (PathWire.profile p)) u := by
  have eq := Attached.Route.Records.caller_iff.mp caller
  exact ⟨w.site.pc.trans (congrArg Tree.base eq),w.control.ctrl,
    w.control.link.trans (congrArg Tree.link eq),w.control.state,w.more,w.site.pair,w.control.table⟩

theorem Winner.emitted (w : Winner h q root u t k)
    (caller : h.link = (Attached.Route.height p).link)
    (f : Attached.Route.Records p a old d u) (header : Header u) (ok : PackInputs f) :
    ∃ sig v c, f.Emitted q sig v c := by
  obtain ⟨yes,keep⟩ := w.done.selected_iff.mp w.back.2
  obtain ⟨v,c,out⟩ := f.emit_from_memory header (w.ready caller) ok.links ok.menu
    ok.small ok.zero yes keep ok.sources
  exact ⟨_,v,c,out⟩

/-- Charge the winning callback once, after the entire prefix. -/
theorem run_to_output (pre : Run q s u b) {f : Attached.Route.Records p a old d u}
    {sig : Wire.Sig2752 (PathWire.profile p)} {v : MachineState} {c : Nat} (out : f.Emitted q sig v c) :
    ∃ n cost, ∀ fuel, evalWithAnswerFn q (Riscv.execute image (fuel+97339+n) s) =
      ⟨.success,v,cost+c,b+1⟩ := by
  obtain ⟨n,cost,r⟩ := pre.execute
  refine ⟨n,cost,fun fuel => ?_⟩
  rw [r,out.uniform.2 fuel]
  rfl

#print axioms Winner.ready
#print axioms Winner.emitted
#print axioms run_to_output
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
