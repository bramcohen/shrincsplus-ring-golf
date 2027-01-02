import SignLogA5Responses2752

/-! Instructions charged to an offer and a possible new refusal.
See SignLogA5Credit2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count)
open Stores.OwnerOffer.Callback (status drawn Done Resume decoded refusals)
open Uniform2752.CountScreen (layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def credit (s : MachineState) : ℕ := 138 * slots s + 12127 * (14 - pad s)

variable {s t u v : MachineState} {l : Tree} {a : BitVec 256} {h : Hash} {j : ℕ}

theorem creditBound (lim : slots s ≤ 1150000) : credit s ≤ 158869778 := by
  unfold credit
  omega

theorem Ready.positive (ready : Ready l s) : 1 ≤ slots s := by
  by_contra bad
  apply ready.more
  apply BitVec.eq_of_toNat_eq
  change (count s).toNat = 0
  unfold slots at bad
  omega

theorem Ready.reserve (ready : Ready l s) (small : pad s < 14) : 12265 ≤ credit s := by
  have := ready.positive
  unfold credit
  omega

theorem Ready.spent (ready : Ready l s) (done : Stores.OwnerOffer.Callback.Done l s t a) :
    slots t + 1 = slots s := by
  have one := ready.positive
  unfold slots at one ⊢
  rw [done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from one),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem creditResume (ready : Ready l s) (done : Stores.OwnerOffer.Callback.Done l s t a)
    (zero : status s a = 0) (small : pad s < 14)
    (total : j ≤ 12265) (cheap : ¬ drawn s a → j ≤ 138) :
    j + credit t ≤ credit s ∧ slots t + 1 = slots s ∧ pad t < 14 := by
  have step := ready.spent done
  unfold credit
  by_cases hit : drawn s a
  · have bad : ¬ (layer 0).Screened (decoded a) := by
      intro yes
      rw [status,if_pos hit,if_pos yes] at zero
      exact absurd zero (by decide)
    rw [status,if_pos hit,if_neg bad] at zero
    have lim : (s.getMem 0x18f8 + 1).toNat < 14 := by
      by_contra large
      rw [if_neg large] at zero
      exact absurd zero (by decide)
    have changePad : pad t = pad s + 1 ∧ pad t < 14 := by
      unfold pad at small ⊢
      rw [done.pad,refusals,if_pos ⟨hit,bad⟩]
      refine ⟨?_,lim⟩
      rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  · have same : pad t = pad s := by
      unfold pad
      rw [done.pad,refusals,if_neg (fun x => hit x.1)]
    have := cheap hit
    omega

theorem OfferAgreement.after (agree : OfferAgreement s u)
    (first : Stores.OwnerOffer.Callback.Done l s t (h (query s))) (second : Stores.OwnerOffer.Callback.Done l u v (h (query u))) :
    count v = count t ∧ v.getMem 0x18f8 = t.getMem 0x18f8 := by
  have eq : drawn u (h (query s)) ↔ drawn s (h (query s)) := by
    unfold drawn
    rw [agree.target]
  refine ⟨by rw [second.debit,first.debit,agree.number],?_⟩
  rw [second.pad,first.pad,agree.same]
  simp only [refusals,eq,agree.pad]

#print axioms creditBound
#print axioms Ready.positive
#print axioms Ready.reserve
#print axioms Ready.spent
#print axioms creditResume
#print axioms OfferAgreement.after
end Alias29.U2752.LogCap.OwnerPass
