import VerifierWireRecords
namespace Alias29.U2752.Verifier.FixedWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 25000
structure Fields (s : MachineState) {k : Fin 4} (sig : Wire.Sig2752 k) : Prop where
 guard : Record s 0x2000 sig.guard.val
 marks : ∀ j, Record s (slot 0x2020 j.val) (sig.marks j).val
 lastTip : Record s 0x3080 sig.lastTip.val
 leafNonce : ∀ j, Record s (slot 0x30a0 j.val) (sig.leafNonce j).val
 ringNonce : Record s 0x3120 sig.ringNonce.val
 top : Record s 0x3140 sig.top.val
 leaf : ∀ j, Record s (slot 0x3160 j.val) (sig.leaf j).val
variable {s : MachineState} {b : Bytes 2752} {k : Fin 4} {sig : Wire.Sig2752 k}
private theorem block (a : Outputs s (Wire.pack sig)) (i : Nat) {n : Nat} (f : Fin n → Nat)
  (last : i+n ≤ 143)
  (listed : ((Wire.fields sig).drop (i+1)).take n = List.ofFn f) (j : Fin n) :
  Record s (slot (0x2000 + 32*i) j.val) (f j) := by
 have entry : (Wire.fields sig).getD (i+j.val+1) 0 = f j := by
  have eq := congrArg (fun xs => xs[j.val]?) listed
  change (((Wire.fields sig).drop (i+1)).take n)[j.val]? = (List.ofFn f)[j.val]? at eq
  rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop, List.getElem?_ofFn,
   dif_pos j.isLt] at eq
  rw [List.getD_eq_getElem?_getD, Nat.add_right_comm, eq]
  rfl
 have address : slot (0x2000 + 32*i) j.val = slot 0x2000 (i+j.val) := by
  rw [slot, slot, Nat.mul_add, Nat.add_assoc]
 rw [address, ← entry]
 exact a.packed _ (by omega)
theorem Outputs.fields (a : Outputs s (Wire.pack sig)) : Fields s sig := by
 refine ⟨a.packed 0 (by decide), ?_, a.packed 132 (by decide), ?_,
  a.packed 137 (by decide), a.packed 138 (by decide), ?_⟩
 · exact block a 1 (fun j => (sig.marks j).val) (by decide) rfl
 · exact block a 133 (fun j => (sig.leafNonce j).val) (by decide) rfl
 · exact block a 139 (fun j => (sig.leaf j).val) (by decide) rfl
theorem Outputs.unpacked (a : Outputs s b) (h : Wire.unpack k b = some sig) : Fields s sig := by
 rw [← (Wire.unpack_eq_some_iff k b sig).mp h] at a
 exact a.fields
theorem Fields.ring (a : Fields s sig) : (s.getMem 0x3120).toNat = sig.ringNonce.val :=
 (a.ringNonce.one (by have := sig.ringNonce.isLt; omega)).1
theorem Fields.nonce (a : Fields s sig) (j : Fin 4) :
  (s.getMem (slot 0x30a0 j.val)).toNat = (sig.leafNonce j).val := by
 have small : ∀ i : Fin 4, Wire.leafNonceR i ≤ 8 := by decide
 exact ((a.leafNonce j).one ((sig.leafNonce j).isLt.trans_le
  ((small j).trans (by decide)))).1
theorem Fields.quotient (a : Fields s sig) :
  Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val :=
 (a.top.two (sig.top.isLt.trans_le (by decide))).1
theorem Fields.sibling (a : Fields s sig) (j : Fin 4) :
  let p := slot 0x3160 j.val
  Last.wide (s.getMem p) (s.getMem (p+8)) = (sig.leaf j).val := by
 have small : ∀ i : Fin 4, 2^(Wire.leafW i) * Wire.leafH i ≤ 2^128 := by decide
 exact ((a.leaf j).two ((sig.leaf j).isLt.trans_le (small j))).1
#print axioms Outputs.fields
#print axioms Outputs.unpacked
#print axioms Fields.ring
#print axioms Fields.nonce
#print axioms Fields.quotient
#print axioms Fields.sibling
end Alias29.U2752.Verifier.FixedWire
