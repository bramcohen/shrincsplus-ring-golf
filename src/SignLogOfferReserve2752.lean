import SignLogOfferPriced2752
import SignRouteOfferLoop


/-! See docs/reduction/SignLogOfferLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)

open Attached.Route.LowerCall (Transfer)
open Stores.UpperOffer.Callback (status refusals)
open Uniform2752.CountScreen (layer)

def pad (s : MachineState) := (s.getMem 0x18f8).toNat

def reserve (s : MachineState) := (14 - pad s) * 65536

theorem last_bonus (small : pad s < 14) : bonus l h s ≤ reserve s := by
  unfold bonus reserve
  split <;> omega

theorem again_zero (a : Again h l s t) :
    status (parent l) s (h (query (parent l) s)) = 0 := by
  have src := a.next.src
  cases a.done.exit with
  | resume no _ _ => exact no
  | stop _ back => exact absurd (src.symm.trans back.2) (by decide)
  | last _ _ back => exact absurd (src.symm.trans back.2) (by decide)
  | veto _ _ back => exact absurd (src.symm.trans back.2) (by decide)
  | select _ _ back _ => exact absurd (src.symm.trans back.2) (by decide)

theorem again_bonus (a : Again h l s t) (small : pad s < 14) :
    pad t < 14 ∧ bonus l h s + reserve t = reserve s := by
  have zero := again_zero a
  have eq := a.done.pad
  unfold status at zero
  unfold refusals at eq
  unfold bonus reserve pad
  unfold pad at small
  split
  next yes =>
    rw [if_pos yes] at zero
    split at zero
    · contradiction
    next bad =>
      rw [if_pos ⟨yes,bad⟩] at eq
      rw [eq]
      split at zero
      next lt =>
        have inc : (s.getMem 0x18f8 + 1).toNat = (s.getMem 0x18f8).toNat + 1 := by
          rw [BitVec.toNat_add,show (1:Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
        rw [inc] at lt ⊢
        omega
      · contradiction
  next no =>
    rw [if_neg (fun x => no x.1)] at eq
    rw [eq]
    exact ⟨small,Nat.zero_add _⟩

theorem again_slots (a : Again h l s t) : 0 < slots t := by
  apply Nat.pos_of_ne_zero
  intro eq
  exact a.more (BitVec.eq_of_toNat_eq eq)

theorem length_le : (offerCalls l s).length ≤ 1 := by
  unfold offerCalls
  split <;> simp

end Alias29.U2752.SignerLog.Scan.Offers
