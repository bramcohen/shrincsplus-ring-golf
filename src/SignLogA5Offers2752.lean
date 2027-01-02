import SignLogA5Typed2752
import SignLogOwnerLocal2752

/-! Query at the owner callback. See SignLogA5Offers2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (words query)
open Attached.Route (OwnerInputs)
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Wire (query_word)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure OfferAt (p : Place) (s : MachineState) : Prop where
  tag : (s.getMem 4328).toNat = p.1.val
  pos : (s.getMem 4320).toNat = Packets.pos p

variable {p : Place} {s t : MachineState}

theorem OfferAt.move (a : OfferAt p s) (keep : OwnerInputs s t) : OfferAt p t :=
  ⟨(congrArg BitVec.toNat (keep 4328 (by decide))).trans a.tag,
    (congrArg BitVec.toNat (keep 4320 (by decide))).trans a.pos⟩

theorem Front.offers {x : Paid} {d w u a b : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) : OfferAt x.p a ∧ OfferAt x.p b := by
  have left : OfferAt x.p a := by
    constructor
    · rw [f.pair.first.ready.fields 4328 (by decide) (by decide),
        f.ring.fields 4328 (by unfold Attached.Route.Fields; decide),f.ring.coords.first,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.1.isLt; omega)]
    · rw [f.pair.first.ready.fields 4320 (by decide) (by decide),RingRows.ringPosition f.ring]
  exact ⟨left,(congrArg BitVec.toNat f.pair.offer.tag).trans left.tag,
    (congrArg BitVec.toNat f.pair.offer.pos).trans left.pos⟩

theorem OfferAt.allowed (a : OfferAt p s) : permitted (.leaf p) (query s) := by
  have lim := p.1.isLt
  apply Packets.offer_permitted p 0 rfl
  · rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,BitVec.toNat_or,
      BitVec.toNat_shiftLeft,a.tag,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    change (p.1.val * 2^12 ||| 4) = p.1.val * 4096 + 4
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 4 < 2^12 by decide)]
    rfl
  · rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,a.pos,Packets.pos]
    change _ = p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)
    omega

theorem OfferAt.checked (a : OfferAt p s) : ownerChecked (.leaf p) (query s) := by
  have lim := p.1.isLt
  have low : Packets.w0 (query s) = p.1.val * 4096 + 4 := by
    rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,BitVec.toNat_or,
      BitVec.toNat_shiftLeft,a.tag,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    change (p.1.val * 2^12 ||| 4) = p.1.val * 4096 + 4
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 4 < 2^12 by decide)]
    rfl
  refine ⟨a.allowed,fun _ => ?_⟩
  unfold Packets.w0 at low
  constructor <;> omega

#print axioms OfferAt.checked
#print axioms OfferAt.move
#print axioms Front.offers
#print axioms OfferAt.allowed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open SignerLog.Scan.TargetStages.Issue (ownerStop)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Uniform2752.Digest (Place)
open TargetStages.Retry.A5 (drySteps OfferAt)
open Callback (drawn Returned)
variable {p : Place} {l : Tree} {s : MachineState} {h : Hash}

theorem enterGood (loc : OfferAt p s) (h : Hash) (pc : s.pc = l.base)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed p h s u 40 [query s] ∧ Answered l s u (h (query s)) := by
  obtain ⟨u,pre,pos,_,_,_,_,_⟩ := check pc ctrl
  obtain ⟨t,all,called⟩ := submit pc ctrl more pair
  obtain ⟨c,run⟩ := Walk.remove (j := 20) pre all rfl
  obtain ⟨pkt,op⟩ := called.packet_run sp
  have first : Walk.ownerCheck (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have rest : Walk.ownerCheck (before l) 20 u.pc := by
    rw [pos,if_neg more]; cases l <;> decide +kernel
  have pack : Walk.ownerCheck (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  have a := Walk.ownerSteps (before_old l) (before_new l) first pre le_rfl
  have b := Walk.ownerSteps (before_old l) (before_new l) rest run le_rfl
  have d := Walk.ownerSteps (before_old l) (before_new l) pack pkt le_rfl
  have atHash : (packet t).pc = 0x2130 := rfl
  have path := TargetStages.Issue.OwnerExit.stopped h ((a.trans b).trans d)
    (by rw [atHash]; decide)
  have words : CodeAt image 0x20ec packetCode := (before_new l).2.1
  have go : ¬ ownerStop (packet t) := by unfold ownerStop; rw [atHash]; decide
  have fetchCall : fetch image (packet t) = some (.base .ECALL) :=
    (CodeAt.fetch_at words 17 0x73 rfl _ atHash).trans rfl
  have valid := loc.checked
  have ask := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed.hash (q := h) (p := p) go fetchCall op.mode op.valid
    (by rw [op.input]; exact valid)
  rw [op.input] at ask
  have ordinary := drySteps path ((a.trans b).trans d)
  exact ⟨_,(_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed.empty (p := p) path ordinary.2).trans ask,called.answered _⟩

theorem Ready.goodBody (loc : OfferAt p s) (ready : Ready l s) (h : Hash) :
    ∃ v i, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed p h s v i [query s] ∧ i ≤ 12240 ∧
      (¬ drawn s (h (query s)) → i ≤ 113) ∧
      Signer.Scan.Stores.OwnerOffer.Callback.Returned l s v (h (query s)) := by
  obtain ⟨u,first,out⟩ := enterGood loc h ready.pc ready.ctrl ready.sp ready.more ready.pair
  obtain ⟨v,d,k,run,r,le,cheap,_⟩ :=
    Signer.Scan.Stores.OwnerOffer.Callback.Capped.after_hash out ready.sp ready.table
  have bound := run.le_cycles
  have body := SignerLog.Scan.TargetStages.Issue.OwnerExit.stopped h run
    (by rw [r.pc]; cases l <;> decide)
  exact ⟨v,_,first.trans (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed.empty body (drySteps body run).2),
    by omega,fun no => by have := cheap no; omega,r⟩

#print axioms enterGood
#print axioms Ready.goodBody
end Alias29.U2752.LogCap.OwnerPass
