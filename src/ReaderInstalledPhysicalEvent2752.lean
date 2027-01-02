import ReaderInstalledSequence2752
import SignLogTraceReplay2752
import SignLogA5Offers2752

/-! See ReaderInstalledProducer2752 §46. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query count words)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (payload digit upperDigits digit_bound upper_bound)
open Uniform2752.GiveUp.LogRows.Orders (Index)
open Uniform2752.Asked (projected)
open Issue (Prefix ownerStop)
open InstalledRows (mask)
open LogCap.OwnerPass (OwnerEvent pad slots)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s u t : MachineState} {h : Hash} {l : Tree} {p : Place}
    {i j n : ℕ} {c : Fin (newCT 0)}

def offerIndex (u : MachineState) : Index :=
  payload.symm (fun k => words u (k.val + 2))

theorem OfferAt.packetEq (loc : OfferAt p u) :
    query u = OfferClass.packet 0 (digit p 0) (upperDigits p 0) (payload (offerIndex u)) := by
  rw [offerIndex,Equiv.apply_symm_apply]
  unfold query OfferClass.packet
  congr 1
  funext k
  match k with
  | 0 =>
    have lim := p.1.isLt
    apply BitVec.eq_of_toNat_eq
    rw [OfferClass.word0_toNat (by decide) (digit_bound p 0),words,BitVec.toNat_or,
      BitVec.toNat_shiftLeft,loc.tag,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    change (p.1.val * 2^12 ||| 4) = p.1.val * 4096 + 4
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 4 < 2^12 by decide)]
    rfl
  | 1 =>
    have lim := p.1.isLt
    apply BitVec.eq_of_toNat_eq
    rw [words,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,loc.pos,Packets.pos,
      OfferClass.words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper_bound p 0)]
    change _ = p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)
    omega
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _+6 => rfl

theorem good.masked (run : good h ownerStop (.leaf p) s t n) :
    Prefix image (mask p h) ownerStop s t n := by
  obtain ⟨pre,qs,tr,allowed⟩ := run
  refine (Issue.replay (h₂ := mask p h) pre tr ?_).1
  intro q mem
  unfold mask projected
  exact if_pos (allowed q mem).1

theorem physicalEvent (pre : good h ownerStop (.leaf p) s u i)
    (same : pad u = pad s) (credit : slots u = slots s)
    (more : count u ≠ 0) (carry : (u.getMem 0x18f0).toNat = c.val)
    (loc : OfferAt p u) (path : good h ownerStop (.leaf p) u t j)
    (bound : j ≤ 12265) (done : Done l u t (h (query u))) :
    OwnerEvent (mask p h) l c (InstalledRows.response p (mask p h)) s u t (offerIndex u) i := by
  refine ⟨pre.masked,same,credit,?_,carry,?_,⟨j,path.masked,bound⟩,?_⟩
  · by_contra bad
    apply more
    apply BitVec.eq_of_toNat_eq
    change (count u).toNat = 0
    unfold slots at bad
    omega
  · exact congrArg (mask p h) loc.packetEq
  · have eq : mask p h (query u) = h (query u) := by
      unfold mask projected
      exact if_pos loc.allowed
    rw [eq]
    exact done

#print axioms OfferAt.packetEq
#print axioms good.masked
#print axioms physicalEvent
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
