import SignLogCapChildOwnerPrepared2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders (lowBits lowBits_val wire wire_injective)
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

abbrev decodeLabel := Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded

theorem decode_mod (a : Ans) : (decodeLabel a).val % 2^120 = a.toNat % 2^120 := by
  change payloadNat a % 2^120 = _
  unfold payloadNat
  omega

theorem decode_low (a b : Ans) (eq : decodeLabel a = decodeLabel b) :
    lowBits 119 a = lowBits 119 b := by
  have m := decode_mod a
  rw [eq,decode_mod] at m
  apply Fin.ext
  rw [lowBits_val,lowBits_val]
  omega

def joinQuery (h : Height) (t : MachineState) (j : Nat) (x : RowLabel × RowLabel) : Query :=
  mkQuery 1 (by decide) (joinWords (joinHeader h.value.toNat j.log2 j) (t.getMem 4320) x)

theorem readJoin (x : RowLabel × RowLabel) (a : Fin 4) :
    unpackWord (joinQuery h t j x).2 (a.val+2) = wire x a := by
  unfold joinQuery
  rw [query_word 1 (by decide) _ (by omega)]
  fin_cases a <;> rfl

def joinEmbed (h : Height) (t : MachineState) (j : Nat) : RowLabel × RowLabel ↪ Query where
  toFun := joinQuery h t j
  inj' := by
    intro x y eq
    apply wire_injective
    funext a
    exact (readJoin (h := h) (t := t) (j := j) x a).symm.trans
      ((congrArg (fun q : Query => unpackWord q.2 (a.val+2)) eq).trans (readJoin y a))

def tipQuery (h : Height) (g : Hash) (t : MachineState) (j k : Nat) : Query :=
  let o := j-h.count
  mkQuery 1 (by decide) (tipWords (t.getMem 4320) (BitVec.ofNat 64 o)
    (halfValue g t o 0 (selectByte t k 0)).1 (halfValue g t o 1 (selectByte t k 1)).1)

def TipUnique (h : Height) (g : Hash) (t : MachineState) : Prop :=
  ∀ j, h.count ≤ j → j < 2*h.count →
    Function.Injective (fun k : Fin ((childLayout h).cap j) => tipQuery h g t j k.val)

def tipEmbed (a : TipUnique h g t) (lo : h.count ≤ j) (hi : j < 2*h.count) :
    Fin ((childLayout h).cap j) ↪ Query :=
  ⟨fun k => tipQuery h g t j k.val,a j lo hi⟩

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
