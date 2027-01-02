import SignPathCallback
import SignOwnerWalk

/-! Use the paid route's four earlier path strips at owner return.
The bounds and witnesses for all 36 path sources refer to memory
before the callback, even though the final path runs afterwards. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open Lower (Pairs)
open HT3 (value)
open Stores.OwnerOffer (Tree)
open Stores.OwnerOffer.Callback (Done)
open PathWire (Prior ZeroPads profile owner ownerStart Separated)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s t d old : MachineState} {p : Place} {a b : BitVec 256}
  {h : Tree} {ps : Pairs} {r : Nat}

def PathWire.Prior.earlier (w : Prior p d s) : OwnerCodec.Earlier p s :=
  ⟨d,w.call2,w.first,w.last,w.pairs,w.table,w.lowerTable,w.top,w.lowerRun,
    w.gap3.keeps _,w.gap2.keeps _,w.gap1.keeps _,w.gap0.keeps _⟩

namespace Attached.Route

theorem Records.source_callback (f : Records p a old d s) (done : Done h s t b)
    (trail : OwnerPath.Trail (owner (profile p)) r ps t)
    (sep : Separated (profile p) r ps) (i : Fin 36) (x : Word × Word) :
    (f.callback done).prior.earlier.Source r ps i x ↔ f.prior.earlier.Source r ps i x := by
  unfold OwnerCodec.Earlier.Source
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  apply exists_congr
  intro q
  simp only [OwnerCodec.key,PathWire.ownerNode_callback done trail sep q]

/-- A typed path with one witness from the pre-callback tree memory
for each wire position. -/
def Records.Sources (f : Records p a old d s) (r : Nat) (ps : Pairs)
    (path : OwnerCodec.Path (profile p)) :=
  ∀ i, ∃ x, f.prior.earlier.Source r ps i x ∧
    ∃ small : value x.1 x.2 < 131 * 2^120,
      path i = Wire.pathField (profile p) i (value x.1 x.2) small

theorem Records.callback_walk (f : Records p a old d s) (done : Done h s t b)
    (back : OwnerCodec.Returned (owner (profile p)) r (ownerStart (profile p)) ps t)
    (sep : Separated (profile p) r ps)
    (bound : ∀ i x, f.prior.earlier.Source r ps i x → value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads old) (ready : Reveal.Opening.Ready (OwnerCodec.tip r ps t))
    {head : OwnerCodec.Head} (common : head.agrees r ps t) :
    ∃ path : OwnerCodec.Path (profile p), ∃ v c,
      f.Sources r ps path ∧
      c ≤ 676*OwnerPath.height (owner (profile p))+80889 ∧
      readBuffer v 80 2752 = Wire.pack (head.attach path) ∧
      Wire.unpack (profile p) (readBuffer v 80 2752) = some (head.attach path) ∧
      ∀ (hash : Hash) (fuel : Nat),
        evalWithAnswerFn hash (Riscv.execute image
          (fuel+(676*OwnerPath.height (owner (profile p))+80889)) t) = ⟨.success,v,c,0⟩ := by
  let g := f.callback done
  have bound' : ∀ i x, g.prior.earlier.Source r ps i x → value x.1 x.2 < 131 * 2^120 :=
    fun i x hx => bound i x ((f.source_callback done back.trail sep i x).mp hx)
  obtain ⟨path,v,c,src,cap,pack,roundtrip,run⟩ :=
    OwnerCodec.walk back g.prior.earlier bound' (g.pads.zero z) ready g.number common
  refine ⟨path,v,c,?_,cap,pack,roundtrip,run⟩
  intro i
  obtain ⟨x,hx,eq⟩ := src i
  exact ⟨x,(f.source_callback done back.trail sep i x).mp hx,bound' i x hx,eq⟩

end Attached.Route
end Alias29.U2752.Signer.Scan
