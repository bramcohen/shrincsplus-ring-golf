import SignLogA5History2752
import LeafRetainedReveal

/-! See SignLogA5Bank2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 16000

variable {s t z u d : MachineState} {x : Paid} {y : ℕ}

def TopBank (s : MachineState) : Prop :=
  ∀ k, k < 389340 → (OwnerCodec.bytes (Alias29.U2752.Retained.read s k)).toNat < 2^121 * 131

theorem TopBank.move (b : TopBank s) (kept : Alias29.U2752.Retained.Kept s t) : TopBank t := by
  intro k hk
  rw [kept k hk]
  exact b k hk

theorem TopBank.marks (b : TopBank s) (leaf : (s.getMem 0x1100).toNat < 412)
    (j : ℕ) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (Attached.markValue .ht2 s j)).toNat < 2^121 * 131 := by
  exact b (Reveal.Top.mark (s.getMem 0x1100).toNat j s)
    (Reveal.Top.mark_bounds (s := s) leaf hj).2.2

private theorem highTwo (v : Reveal.Record) (hi : v.third = 2) :
    ¬ (OwnerCodec.bytes v).toNat < 2^121 * 131 := by
  rw [OwnerCodec.bytes,hi,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (v.second ++ v.first).isLt,Nat.shiftLeft_eq]
  have bound : 2^121 * 131 ≤ (2 : Word).toNat * 2^(64+64) := by decide
  exact Nat.not_lt.mpr (bound.trans (Nat.le_add_right _ _))

theorem badFirst (bad : ∀ k : ℕ, k < 42 →
    s.getWord32 (Reveal.Top.high (945 * (s.getMem 0x1100).toNat + k)) = 2) :
    ¬ (OwnerCodec.bytes (Attached.markValue .ht2 s 0)).toNat < 2^121 * 131 := by
  apply highTwo
  change (s.getWord32 (Reveal.Top.high (945 * (s.getMem 0x1100).toNat +
    (41 - (Reveal.digit s 0).toNat)))).zeroExtend 64 = 2
  rw [bad _ (by omega)]
  rfl

theorem badHandoff (bad : z.getMem 0x70a90 = 2) : ¬ handedStep x d .ht2 s y u z := by
  rintro ⟨_,_,_,_,_,_,_,stage,_,hand,bounds⟩
  have written := hand.after.marks 0 (by decide)
  have hi : (Attached.markValue .ht2 stage.first 0).third = 2 :=
    written.2.2.symm.trans bad
  exact highTwo _ hi (bounds.2.2 0 (by decide))

#print axioms TopBank.move
#print axioms TopBank.marks
#print axioms badFirst
#print axioms badHandoff
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
