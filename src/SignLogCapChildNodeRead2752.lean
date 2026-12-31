import SignLogCapChildRowLayout2752
import SignOwnerHeapBounds

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word)
open Heap (FitsRows beginAt limitAt)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t : MachineState} {i j n : Nat} {a : Word} {h : Height}

private theorem moved (a : Word) (c k : Nat) :
    rowEnd a c k = a + atByte (72*(k*c)) := by
  rw [rowEnd,show k*(72*c) = 72*(k*c) by ring]

theorem nodeFace {cs : List Nat} (nodes : Nodes cs i a s) (fit : FitsRows cs i a n)
    (lo : i ≤ j) (hi : j < 2*n) :
    ∃ leaf o, Face j leaf (a + atByte (72*rowPrior cs i j)) (atByte (32*rowCap cs i j)) o s := by
  induction cs generalizing i a with
  | nil => rw [FitsRows] at fit; omega
  | cons c cs ih =>
    rw [Nodes] at nodes
    rw [rowPrior,rowCap]
    by_cases here : j < 2*i
    · rw [if_pos here,if_pos here]
      have one := (nodes.1 (j-i) (by omega)).toFace
      rw [Nat.add_sub_of_le lo,moved] at one
      exact ⟨_,_,one⟩
    · rw [if_neg here,if_neg here]
      rw [FitsRows] at fit
      obtain ⟨leaf,o,f⟩ := ih nodes.2 fit.2.2.2.2 (by omega)
      rw [moved,BitVec.add_assoc,atByte,atByte,← BitVec.ofNat_add,← Nat.mul_add] at f
      exact ⟨leaf,o,f⟩

theorem nodeStart {leaf : Bool} {o : Word} (lo : 2 ≤ j)
    (f : Face j leaf (atByte ((childLayout h).base j))
      (atByte (32*(childLayout h).cap j)) o t) :
    beginAt t j = (childLayout h).base j ∧
    limitAt t j = (childLayout h).slot j ((childLayout h).cap j) := by
  let L := childLayout h
  have bound := L.bound (j+1) (by omega)
  rw [L.step j lo] at bound
  have stop : 0x104000 + 72 * Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.slotsF h.value.toNat <
      0x800000 := by cases h <;> decide
  have base : L.base j < 2^32 := by
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.base
    omega
  have lim : L.base j + 32*L.cap j < 2^32 := by
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.base
    omega
  have small (x : Nat) (hx : x < 2^32) :
      (((atByte x).truncate 32).zeroExtend 64).toNat = x := by
    rw [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),Nat.mod_eq_of_lt hx]
  constructor
  · have first : TopSeek.first t (framePtr j) = ((atByte (L.base j)).truncate 32).zeroExtend 64 := by
      rw [TopSeek.first_eq]
      exact congrArg (BitVec.zeroExtend 64) f.start
    rw [beginAt,first]
    exact small _ base
  · have limit : word t (framePtr j) 8 =
        (((atByte (L.base j) + atByte (32*L.cap j))).truncate 32).zeroExtend 64 :=
      congrArg (BitVec.zeroExtend 64) f.limit
    rw [limitAt,limit,atByte,atByte,← BitVec.ofNat_add]
    exact small _ lim

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
