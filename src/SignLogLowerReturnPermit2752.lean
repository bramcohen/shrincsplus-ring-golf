import SignLogLowerReturnSetup2752

/-! The physical request determines the two address words of every
lower callback. A preserved frame suffices after any number of resumes. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent Safe Preserved)
open Stores.UpperOffer (words query)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex heapAllowed)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit upperDigits digit_bound)
open ShrincsGolfCandidate.S2795.Wire (query_word)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def parentDigit (l : Layer) : Fin 4 := ⟨judgeIndex l,by cases l <;> decide⟩

variable {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}

theorem Entry.callbackDigit (entry : Entry x d w l y u s) (fr : Attached.Route.LowerCall.Preserved s t) :
    (t.getMem (parent l).offset).toNat = digit x.p (parentDigit l) := by
  rw [fr (parent l).offset (by cases l <;> unfold Safe <;> decide),
    entry.req.fields (parent l).offset (by cases l <;> unfold Attached.Route.Fields <;> decide)]
  have := x.p.2.1.isLt
  have := x.p.2.2.1.isLt
  have := x.p.2.2.2.isLt
  cases l with
  | ht2 =>
    change (d.getMem 4352).toNat = x.p.2.2.2.val
    rw [entry.req.coords.row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  | ht1 =>
    change (d.getMem 4344).toNat = x.p.2.2.1.val
    rw [entry.req.coords.slot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  | ht0 =>
    change (d.getMem 4336).toNat = x.p.2.1.val
    rw [entry.req.coords.column,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Entry.callbackUpper (entry : Entry x d w l y u s) (fr : Attached.Route.LowerCall.Preserved s t) :
    (t.getMem 4320 >>> (parent l).shift).toNat = upperDigits x.p (parentDigit l) := by
  rw [fr 4320 (by unfold Safe; decide),entry.req.fields 4320 (by unfold Attached.Route.Fields; decide),
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,packed_pos entry.req.coords]
  have := x.p.1.isLt
  have := x.p.2.1.isLt
  have := x.p.2.2.1.isLt
  have := x.p.2.2.2.isLt
  cases l <;> simp only [parent,Stores.UpperOffer.Tree.shift,Keys.pos,parentDigit,judgeIndex,
    upperDigits] <;> omega

theorem Entry.callbackClass (entry : Entry x d w l y u s) (fr : Attached.Route.LowerCall.Preserved s t) :
    permitted (addr (judgeIndex l) x.p) (query (parent l) t) ∧
      row2752 (query (parent l) t) = some (addr (judgeIndex l) x.p) := by
  have word0 : Packets.w0 (query (parent l) t) =
      digit x.p (parentDigit l) * 4096 + (4 + 256 * (parentDigit l).val) := by
    have lim := digit_bound x.p (parentDigit l)
    have tag : (parent l).tag.toNat = 4 + 256 * (parentDigit l).val := by cases l <;> decide
    have small : 4 + 256 * (parentDigit l).val < 2^12 := by cases l <;> decide
    rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,BitVec.toNat_or,
      BitVec.toNat_shiftLeft,entry.callbackDigit fr,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),tag]
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt small]
    rfl
  have word1 : Packets.w1 (query (parent l) t) = upperDigits x.p (parentDigit l) := by
    rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words]
    exact entry.callbackUpper fr
  exact ⟨Packets.offer_permitted x.p (parentDigit l) rfl word0 word1,
    Packets.offer_row x.p (parentDigit l) rfl word0 word1⟩

theorem Entry.callbackAllowed (entry : Entry x d w l y u s) (fr : Attached.Route.LowerCall.Preserved s t) :
    permitted (addr (judgeIndex l) x.p) (query (parent l) t) :=
  (entry.callbackClass fr).1

#print axioms Entry.callbackDigit
#print axioms Entry.callbackUpper
#print axioms Entry.callbackClass
#print axioms Entry.callbackAllowed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
