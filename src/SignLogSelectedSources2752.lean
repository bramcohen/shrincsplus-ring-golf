import SignLogSelectedWitness2752
import SignPathOwner

/-! Identify each slot of any returned tail using the earlier physical walk.
See SignLogLinkedProducer2752. -/
namespace Alias29.U2752.Signer.Scan.PathWire.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem tail_sources {p : Place} {s : MachineState} {ps : Lower.Pairs} {r : Nat}
    (entry : OwnerCodec.Returned (owner (profile p)) r (ownerStart (profile p)) ps s)
    (e : OwnerCodec.Earlier p s)
    (bound : ∀ i x, e.Source r ps i x → value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads s) {path : OwnerCodec.Path (profile p)}
    (tail : Tail (profile p) r ps s path) :
    ∀ i, ∃ x, ∃ a : e.Source r ps i x,
      path i = Wire.pathField (profile p) i (value x.1 x.2) (bound i x a) := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  obtain ⟨w,spec⟩ := (e.complete out).triples bound (OwnerCodec.pads out z)
  intro i
  have eq := tail i
  rw [← OwnerCodec.afterPath out (total _) (by omega)] at eq
  have same : path i = w i := Fin.ext (eq.symm.trans (spec i).1)
  obtain ⟨x,a,src⟩ := (spec i).2
  exact ⟨x,a,same.trans src⟩

#print axioms tail_sources
end Alias29.U2752.Signer.Scan.PathWire.Selected
