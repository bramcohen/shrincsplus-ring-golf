import Uniform2752NonceVisitOperands

/-! Supply the ordered linked pair from the active binary request list. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


open Physical (Slot nextSlot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var)
variable {p : P} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

theorem pairMember (vis : m.visits = L.reads.requests.cache.examined)
    (act : L.reads.requests.cache.active p) (active : m.active p)
    (yes : L.success p) (h : t.val < 2) (i : Rank p t)
    (mem : yes.choose.2.2.present o t i) :
    MiddleVisit m g (joinPacket p (hs o t h)
      (Width.tip (L p) o t h i false) (Width.tip (L p) o t h i true)) := by
  let x := Width.tip (L p) o t h i false
  let y := Width.tip (L p) o t h i true
  let r := joinPacket p (hs o t h) x y
  have tag : Physical.kind m.active r = .half := by
    apply (Physical.half_iff _ _).mpr
    refine ⟨⟨p,⟨rfl,?_⟩,active⟩,rfl,rfl,rfl⟩
    change 2*o.val+t.val < 2*owners p
    have bound := ownerLt o
    omega
  have dec (b : Bool) : Block.decode p (child r b) = some ⟨o,Width.child t h b,7⟩ :=
    decodeChild h x y b
  have keep (b : Bool) :
      wireLabel (Width.tip (L p) o t h i b) ∈ L.lookup (child r b) :=
    Vectors.projectedMem yes rfl (dec b) (branchIndex h i b)
      (Snapshot.presentBranch h i mem b)
  have pick (b : Bool) : (L.reads.requests.cache.selected (child r b)).isSome :=
    Vectors.isSelected act rfl (dec b)
  let u : {a : Lab // a ∈ L.lookup (child r false)} := ⟨r.x,keep false⟩
  let v : {a : Lab // a ∈ L.lookup (child r true)} := ⟨r.y,keep true⟩
  have linked : L.linkedPair (child r false) (child r true) u.val v.val := by
    have tips := Vectors.operandTips yes h i mem
    exact ⟨p,yes,o,t,h,i,rfl,rfl,mem,tips⟩
  exact Installed.pairVisit g vis tag u v ⟨pick false,pick true⟩
    ((L.binary_iff _ _ u v).mpr linked) rfl rfl

#print axioms pairMember


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
