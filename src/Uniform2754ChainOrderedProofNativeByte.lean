import Uniform2754ChainOrderedProofNativeAfterSheet

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.Radix

/-- Fixed bit stride permits extracting an individual slot without recursive division. -/
def extractFast (L : List Packed.Pair) (n j : ℕ) :=
  if L.length ≤ n ∧ Packed.base L ≤ 2^96 ∧ j < (n+1)^2 then
    (Packed.value L (2^96) (2^(96*(n+1))) >>> (96*j)) % (2^96)
  else unpack (Packed.base L) (Packed.packed L n) j

theorem extractFastEq (L : List Packed.Pair) (n j : ℕ) :
    extractFast L n j = unpack (Packed.base L) (Packed.packed L n) j := by
  unfold extractFast
  split
  · next h =>
    have hl : Fintype.card (Fin L.length) ≤ n := by simpa using h.1
    have hb : (∏ i, (1+L.get i false+L.get i true)) < Packed.base L := by
      simpa [Packed.base,←Packed.point] using Nat.lt_succ_self (Packed.value L 1 1)
    have eq := (getCode L.get n (2^96) hl (hb.trans_le h.2.1) j h.2.2).trans
      (getCode L.get n (Packed.base L) hl hb j h.2.2).symm
    unfold code at eq
    rw [Packed.point,Packed.point,Kernel.unpackAt,←pow_mul,←pow_mul,←Nat.shiftRight_eq_div_pow] at eq
    exact eq
  rfl
#print axioms extractFastEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
