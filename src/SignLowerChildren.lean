import SignLowerPick

/-! Statement and proofs; built by the lead before landing.

The pair `children s x` read at a node of the lower trail is the pair of the two pointers whose
32-bit truncations are stored at the offset 16 of the node, as soon as both pointers are below
`2^32`. This extraction is generic: it needs no height, no layer and no owner path. -/
namespace Alias29.U2752.Signer.Scan.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem zext_trunc_of_lt {x : Word} (h : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)

theorem children_eq {s : MachineState} {x a b : Word} (ha : a.toNat < 2^32) (hb : b.toNat < 2^32)
    (h0 : extractWord32 (s.getMem (x+16)) 0 = a.truncate 32)
    (h1 : extractWord32 (s.getMem (x+16)) 1 = b.truncate 32) :
    children s x = (a, b) := by
  unfold children
  dsimp only
  rw [h0, h1, zext_trunc_of_lt ha, zext_trunc_of_lt hb]

theorem children_fst {s : MachineState} {x a b : Word} (ha : a.toNat < 2^32) (hb : b.toNat < 2^32)
    (h0 : extractWord32 (s.getMem (x+16)) 0 = a.truncate 32)
    (h1 : extractWord32 (s.getMem (x+16)) 1 = b.truncate 32) :
    (children s x).1 = a ∧ (children s x).2 = b := by
  rw [children_eq ha hb h0 h1]
  exact ⟨rfl, rfl⟩

#print axioms children_eq
#print axioms children_fst
end Alias29.U2752.Signer.Scan.Lower
