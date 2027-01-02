import SignPathOwner
import SignPathSelectors
import SignOwnerWinning

/-! One selected owner offer through HALT, with a typed signature
computed from the actual offer, the ring selectors, the decoded row,
and the five traversals' sibling records. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (status Veto)
open HT3 (value)
open OwnerCodec (tip Head)
open PathWire (profile owner ownerStart ownerRow observed Linked Header MenuLinks ZeroPads)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {k : Fin 4} {r : Nat} {s d old : MachineState} {p : Place} {a : BitVec 256}
  {hash : Hash} {head : Head}

theorem PathWire.MenuLinks.opening (menu : MenuLinks (tip r (observed k r s) s))
    (header : Header s) (links : Linked k r s) (root : Pair (regs s)) :
    OwnerFinish.Records (tip r (observed k r s) s) ∧
      OwnerFinish.Menu (tip r (observed k r s) s) := by
  have cell := (links.both root (Nat.zero_le _)).1
  have low := cell.1
  have high := cell.2.1
  refine ⟨⟨?_,?_,fun b => header.selector b,(menu.halves _).node,(menu.halves _).2.1,
    (menu.halves _).node,(menu.quarters _).node,(menu.quarters _).node⟩,
    ⟨(menu.halves _).2.1,(menu.quarters _).2.1,(menu.quarters _).2.1⟩⟩
  · change Reveal.Opening.Node (OwnerPath.chosen r 0 (observed k r s))
    exact ⟨by omega,by omega,cell.2.2⟩
  · change 0x100070 ≤ (OwnerPath.chosen r 0 (observed k r s)).toNat
    omega

namespace Attached.Route

local notation "picked" => ownerRow a (profile p)
local notation "pairs" => observed (profile p) picked s

theorem Records.owner_route (f : Records p a old d s) (header : Header s)
    (root : Pair (regs s)) (links : Linked (profile p) picked s) :
    OwnerFinish.Route (owner (profile p)) picked (ownerStart (profile p)) pairs s := by
  refine ⟨f.index,f.path,PathWire.owner_room _,?_,?_,links.trail root,
    fun _ j => links.high root j,header.table.owner _⟩
  · rw [PathWire.observed_top]
  · rw [PathWire.observed_top]

/-- Only pre-offer memory and the reply to the actual query appear
in the premises. The single compression is included in the cycle bound. -/
theorem Records.selected (f : Records p a old d s) (header : Header s)
    (offer : OwnerFinish.Offer (owner (profile p)) s)
    (links : Linked (profile p) picked s) (menu : MenuLinks (tip picked pairs s))
    (bound : ∀ i x, f.prior.earlier.Source picked pairs i x → value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads old) (hit : status s (hash (query s)) = 1) (good : ¬ Veto s)
    (common : OwnerFinish.Winning head picked pairs s (hash (query s))) :
    ∃ path : OwnerCodec.Path (profile p), ∃ v c,
      f.Sources picked pairs path ∧
      c ≤ 676*OwnerPath.height (owner (profile p))+93283 ∧
      readBuffer v 80 2752 = Wire.pack (head.attach path) ∧
      Wire.unpack (profile p) (readBuffer v 80 2752) = some (head.attach path) ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image
        (fuel+(676*OwnerPath.height (owner (profile p))+93283)) s) = ⟨.success,v,c,1⟩ := by
  have route := f.owner_route header offer.pair links
  obtain ⟨valid,sep⟩ := menu.opening header links offer.pair
  obtain ⟨t,n,c,_,done,steps,cap,back,ready,run⟩ :=
    OwnerFinish.dispatch offer route (fun _ => valid) hit good
  have drawn := (OwnerFinish.selected done hit good).2
  have ok := OwnerFinish.head_agrees done drawn valid sep common
  obtain ⟨path,v,cost,src,lim,data,decode,stop⟩ := f.callback_walk done back
    (links.separated offer.pair) bound z (ready (PathWire.total _)) ok
  refine ⟨path,v,c+cost,src,by omega,data,decode,?_⟩
  intro fuel
  rw [show fuel+(676*OwnerPath.height (owner (profile p))+93283) =
    (fuel+(12394-n)+(676*OwnerPath.height (owner (profile p))+80889))+n by omega,
    run,stop]
  rfl

end Attached.Route
end Alias29.U2752.Signer.Scan
