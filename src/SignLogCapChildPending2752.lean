import SignLogCapChildHeads2752
import SignLogCapTwoBanks2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.Digest (Place)
set_option autoImplicit false

theorem pending {s : MachineState} {x d : Word} (entry : Entry x)
    (apart : d ≠ x+28) (zero : Append.pointer s (x+28) = 0) : Append.Pending s d x := by
  unfold Entry at entry
  have eight : (8 : Word).toNat = 8 := rfl
  have link : (28 : Word).toNat = 28 := rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_,apart,zero⟩
  · intro eq
    subst x
    exact absurd entry.1 (by decide)
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [BitVec.toNat_add_of_lt (by omega)] <;>
      (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [BitVec.toNat_add_of_lt (by omega)] <;>
      (try unfold MEMORY_BYTES) <;> omega
  · apply BitVec.eq_of_toNat_eq
    change ((x.setWidth 32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega

variable {H : Nat} (L : Layout H)

theorem Layout.heads_apart (lc : L.cap 2 = 12250) (rc : L.cap 3 = 12250)
    (k r : Fin 128) : head (L.limit 2) k ≠ head (L.limit 3) r := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [L.head_nat (by decide) lc,L.head_nat (by decide) rc] at e
  have sep := L.ordered (by decide : 2 ≤ 2) (by decide : 2 < 3)
  omega

theorem Layout.banks {l : Tree} {p : Place} {s : MachineState}
    (lc : L.cap 2 = 12250) (rc : L.cap 3 = 12250)
    (lp : Append.pointer s ((Site.owner l).childFrame true + 8) = L.limit 2)
    (rp : Append.pointer s ((Site.owner l).childFrame false + 8) = L.limit 3)
    (lz : ∀ k, Append.pointer s (head (L.limit 2) k) = 0)
    (rz : ∀ k, Append.pointer s (head (L.limit 3) k) = 0) :
    TwoBanks L.occupiedSpace l p s true [] [] :=
  ⟨_,_,_,_,_,_,L.planted (by decide) lc lp lz,L.planted (by decide) rc rp rz,
    L.heads_apart lc rc⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
