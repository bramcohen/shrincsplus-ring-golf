import ReaderInstalledPhysicalEvent2752
import SignLogA5OwnerWalk2752

/-! See ReaderInstalledProducer2752 §49. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {ι : Type} {h : Hash} {l : Tree} {c : Fin (newCT 0)} {f : ι → Ans}
    {s u t v : MachineState} {i j b : ℕ} {x : ι} {xs : List ι}

theorem OwnerEvent.before (ev : OwnerEvent h l c f u v t x j)
    (pre : Prefix image h ownerStop s u i) (same : pad u = pad s)
    (num : slots u = slots s) : OwnerEvent h l c f s v t x (i+j) :=
  ⟨pre.trans ev.pre,ev.same.trans same,ev.credit.trans num,ev.more,
    ev.carry,ev.answer,ev.path,ev.done⟩

theorem OwnerSequence.before (seq : OwnerSequence h l c f u b xs)
    (pre : Prefix image h ownerStop s u i) (same : pad u = pad s)
    (num : slots u = slots s) : OwnerSequence h l c f s (i+b) xs := by
  cases seq with
  | hit ev yes typed => exact .hit (ev.before pre same num) yes typed
  | next ev go tail =>
    rw [← Nat.add_assoc]
    exact .next (ev.before pre same num) go tail

#print axioms OwnerEvent.before
#print axioms OwnerSequence.before
end Alias29.U2752.LogCap.OwnerPass

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree count query Outside)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Done Resume Away status drawn)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open LogCap.OwnerPass (OwnerSequence ownerRegion)
open InstalledRows (mask)
open Issue (ownerStop)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def OrderTrace (h : Hash) (p : Place) (l : Tree) (s : MachineState) (n : ℕ) : Prop :=
  ∃ (c : Fin (newCT 0)) (b : ℕ) xs, (s.getMem 0x18f0).toNat = c.val ∧ b ≤ n ∧
    OwnerSequence (mask p h) l c (InstalledRows.response p (mask p h)) s b xs

variable {h : Hash} {p : Place} {l : Tree} {s u t : MachineState} {i j n : ℕ}

theorem OrderTrace.selected (loc : OfferAt p s) (more : count s ≠ 0)
    (path : good h ownerStop (.leaf p) s t j) (bound : j ≤ 12265)
    (done : Done l s t (h (query s))) (yes : t.getReg .x10 = 1) (typed : Typed t) :
    OrderTrace h p l s j := by
  have ok := (done.selected_iff.mp yes).1
  have d : drawn s (h (query s)) := by
    by_contra no
    rw [status,if_neg no] at ok
    exact absurd ok (by decide)
  have small : (s.getMem 0x18f0).toNat < newCT 0 := by
    rw [← d.2]
    exact Nat.mod_lt _ (by decide)
  let c : Fin (newCT 0) := ⟨_,small⟩
  exact ⟨c,0,[offerIndex s],rfl,Nat.zero_le _,
    .hit (physicalEvent (c := c) goodRefl rfl rfl more rfl loc path bound done) yes typed⟩

theorem OrderTrace.resume (tail : OrderTrace h p l t n)
    (loc : OfferAt p s) (more : count s ≠ 0)
    (path : good h ownerStop (.leaf p) s t j) (bound : j ≤ 12265)
    (done : Done l s t (h (query s))) (go : Resume l s t) :
    OrderTrace h p l s (j+n) := by
  obtain ⟨c,b,xs,carry,le,seq⟩ := tail
  rw [done.frame 0x18f0 (by unfold Away Outside; decide) (by decide)] at carry
  exact ⟨c,0+b,offerIndex s :: xs,carry,by omega,
    .next (physicalEvent goodRefl rfl rfl more carry loc path bound done) go seq⟩

theorem OrderTrace.before (tail : OrderTrace h p l u n)
    (pre : good h ownerStop (.leaf p) s u i) (stable : StableWords s u) :
    OrderTrace h p l s (i+n) := by
  obtain ⟨c,b,xs,carry,le,seq⟩ := tail
  rw [stable.region 0x18f0 (by unfold ownerRegion; decide)] at carry
  exact ⟨c,i+b,xs,carry,by omega,seq.before pre.masked
    (congrArg BitVec.toNat stable.pad) (congrArg BitVec.toNat stable.quiet.number)⟩

#print axioms OrderTrace.selected
#print axioms OrderTrace.resume
#print axioms OrderTrace.before
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
