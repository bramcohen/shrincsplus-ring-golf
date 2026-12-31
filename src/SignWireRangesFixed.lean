import SignOwnerRanges

/-! Statement and proofs; built by the lead before landing.

The first 144 wire fields of an assembled signature are the fixed values. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (Head tip)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 14000

theorem Ranges.fixed_field {v : Nat → Nat} (h : Ranges v) {k : Fin 4}
    (ys : OwnerCodec.Path k) {i : Nat} (hi : i < 144) :
    (Wire.fields (h.head.attach ys)).getD i 0 = v i := by
  rw [h.fields ys, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact hi), List.getElem?_ofFn]
  simp only [hi, dite_true, Option.getD_some]

#print axioms Ranges.fixed_field
end Alias29.U2752.Signer.Scan.OwnerFinish
