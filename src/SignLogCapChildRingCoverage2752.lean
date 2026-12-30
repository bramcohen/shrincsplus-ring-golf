import SignRingToMenu
import SignLogCapChildRingRange2752
import SignLogRingPosition2752
import SignLogRingPacked2752
import SignLogRingLimit2752

/-! All sibling and guard requests have witnesses after metadata setup.
See SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Stores.RingMeta (Ordinary item position_bound sibling_bound sibling read_pair read_digits digitAt)
open Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits (limit)
open Uniform2754.Calls (cap)

def Legal (d : ℕ) (s : MachineState) : Prop :=
  (s.getMem 4368).toNat < 2^d ∧ (∀ i, i < 47 → (s.getByte (digitAt i)).toNat ≤ limit i) ∧
    (s.getByte (digitAt 45)).toNat ≤ 13

theorem truncate16 {x : Word} (hx : x.toNat < 2049) :
    (x.truncate 16).toNat = x.toNat := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem coverage (ok : Legal d s) (hd : d ≤ 6) (caps : Caps s) (r : Ordinary s t) :
    InRange d t := by
  constructor
  · intro j _ hi
    obtain ⟨a,b⟩ := sibling_bound ok.1 hd j
    change (extractHalfword (t.getMem (Stores.RingMeta.slot j)) 1).toNat < _
    rw [r.saved j (by omega),item,(read_pair _ _ _ _ _ _).2]
    unfold sibling at a b
    rw [truncate16 b]
    exact lt_min a b
  · intro j _ hi
    have lim := ok.2.1 j (by omega)
    rw [limit,if_neg (by omega)] at lim
    unfold degree
    change (extractByte (t.getMem (Stores.RingMeta.slot j)) 6).toNat ≤
      if j = 45 then 35 else (extractByte (t.getMem (Stores.RingMeta.slot j)) 5).toNat
    rw [r.saved j (by omega),item,(read_digits _ _ _ _ _ _).2,(read_digits _ _ _ _ _ _).1]
    split
    next last => subst j;exact lim
    next less =>
      have small : cap j < 2^8 := by unfold cap; split_ifs <;> decide
      rw [caps j (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      exact lim
  · obtain ⟨a,b⟩ := position_bound ok.1 hd (45+1)
    change (extractHalfword (t.getMem (Stores.RingMeta.slot 45)) 0).toNat < _
    rw [r.saved 45 (by decide),item,(read_pair _ _ _ _ _ _).1,truncate16 b]
    rw [← Nat.add_assoc] at a
    exact lt_min a b
  · change (extractByte (t.getMem 5160) 6).toNat ≤ 22
    rw [r.outside 5160 (by decide) (by decide) (.inl (by decide))]
    exact ok.2.1 46 (by decide)
  · change (extractByte (t.getMem (Stores.RingMeta.slot 45)) 6).toNat ≤ 13
    rw [r.saved 45 (by decide),item,(read_digits _ _ _ _ _ _).2]
    exact ok.2.2

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
