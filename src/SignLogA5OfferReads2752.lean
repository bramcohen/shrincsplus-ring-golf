import SignLogA5LivePath2752

/-! See SignLogA5OfferReads2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open PathWire (profile owner observed follow)
open OwnerPath (top chosen sibling)
open Reveal.Opening (Row half quarter)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

theorem inMenu (z : Slot h) : PathWire.InMenu (addrOf z) := by
  have := Stores.Owner.Heap.width h
  exact PathWire.InMenu.ptr (i := 128*z.1.val+z.2.val) (by omega)

theorem Lane.menu (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    PathWire.MenuLinks (OwnerCodec.tip r (observed K r s) s) ∧
      menuBounds (OwnerCodec.tip r (observed K r s) s) := by
  let w := OwnerCodec.tip r (observed K r s) s
  obtain ⟨j,leaf,hi,pick⟩ := lane.tip start size r
  have halves (side : Bool) :
      ∃ z ∈ L, 20 ≤ z.2.val ∧ Row.half.child w (w.getReg .x17) side = addrOf z :=
    pick.halves lane leaf hi side
  obtain ⟨x,hx,tx,sel⟩ := halves (Row.half.side w)
  have halfAt : half w = addrOf x := sel
  have quarters (side : Bool) :
      ∃ z ∈ L, z.2.val < 20 ∧ Row.quarter.child w (half w) side = addrOf z := by
    rw [halfAt]
    exact lane.quarters x hx tx side
  have links : PathWire.MenuLinks w := by
    constructor
    · intro side
      obtain ⟨z,_,_,eq⟩ := halves side
      rw [eq]
      exact inMenu z
    · intro side
      obtain ⟨z,_,_,eq⟩ := quarters side
      rw [eq]
      exact inMenu z
  refine ⟨links,?_⟩
  change menuBounds w
  obtain ⟨l,hl,_,left⟩ := halves (!(Row.half.side w))
  obtain ⟨b,hb,_,right⟩ := quarters (!(Row.quarter.side w))
  obtain ⟨q,hq,small,chosen⟩ := quarters (Row.quarter.side w)
  have first : Row.half.sibling w (w.getReg .x17) = addrOf l := left
  have second : Row.quarter.sibling w (half w) = addrOf b := right
  have last : quarter w = addrOf q := chosen
  rw [menuBounds,first,second,last]
  exact ⟨lane.marks l hl,lane.marks b hb,lane.nonce q hq small⟩

theorem Lane.reads (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1)) : OfferReads p s := by
  obtain ⟨menu,bounds⟩ := lane.menu start size p.rowIndex
  exact ⟨lane.links start size p.rowIndex,menu,lane.small start size p.rowIndex,bounds⟩

theorem Book.offerReads (a : Book A c L s t) (ok : Values h A c s) (eq : h = height p.p)
    (roots : Roots h c s t) (start : Starts A c s) : OfferReads p s ∧ OfferReads p t := by
  have countEq : h.count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1) := by rw [eq,countTop]
  have right : Starts A c t := by rw [Starts,roots.left,roots.right]; exact start
  obtain ⟨l,r⟩ := a.lanes ok
  exact ⟨l.reads start countEq,r.reads right countEq⟩

theorem startPair (l : At A c 2 (s.getReg .x17)) (r : At A c 3 (s.getReg .x18)) :
    Starts A c s :=
  ⟨⟨2,by decide,by decide,l⟩,3,by decide,by decide,r⟩

#print axioms inMenu
#print axioms Lane.menu
#print axioms Lane.reads
#print axioms Book.offerReads
#print axioms startPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
