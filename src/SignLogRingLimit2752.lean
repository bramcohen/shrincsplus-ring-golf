import SignLogRingAlphabet2752
import SignLogRingDecode2752

/-! Establish the digit bounds directly from the stored decoder words.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Images
open Alias29.Images.Fields (Mem seq1)
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt)
open Uniform2754.Calls (cap)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem seq_limit (m : Mem) (u v j k : ℕ) (hk : k < 8) (hi : 8*j+k < 47) :
    (extractByte (seq1 m u v (BitVec.ofNat 64 (5120+8*j))) k).toNat ≤ limit (8*j+k) := by
  have hj : j ≤ 5 := by omega
  interval_cases j
  · rw [show limit (8*0+k) = (if k < 4 then 7 else 6) by unfold limit cap;split_ifs <;> omega]
    have b := group_bound (m 5120)
      (Alphabet.topOK (u%255) (Nat.mod_lt (u) (by decide)))
      (Alphabet.secondOK (u/255%255) (Nat.mod_lt (u/255) (by decide)))
      hk
    exact b
  · rw [show limit (8*1+k) = (8) by unfold limit cap;split_ifs <;> omega]
    have b := group_bound (m 5128)
      (Alphabet.middleOK (v%1445) (Nat.mod_lt (v) (by decide)))
      (Alphabet.middleOK (v/1445%1445) (Nat.mod_lt (v/1445) (by decide)))
      hk
    simp only [ite_self] at b
    exact b
  · rw [show limit (8*2+k) = (8) by unfold limit cap;split_ifs <;> omega]
    have b := group_bound (m 5136)
      (Alphabet.middleOK (v/1445/1445%1445) (Nat.mod_lt (v/1445/1445) (by decide)))
      (Alphabet.middleOK (v/1445/1445/1445%1445) (Nat.mod_lt (v/1445/1445/1445) (by decide)))
      hk
    simp only [ite_self] at b
    exact b
  · rw [show limit (8*3+k) = (8) by unfold limit cap;split_ifs <;> omega]
    have b := group_bound (m 5144)
      (Alphabet.middleOK (v/1445/1445/1445/1445%1445) (Nat.mod_lt (v/1445/1445/1445/1445) (by decide)))
      (Alphabet.middleOK (v/1445/1445/1445/1445/1445%1445) (Nat.mod_lt (v/1445/1445/1445/1445/1445) (by decide)))
      hk
    simp only [ite_self] at b
    exact b
  · rw [show limit (8*4+k) = (7) by unfold limit cap;split_ifs <;> omega]
    have b := group_bound (m 5152)
      (Alphabet.lastOK (v/1445/1445/1445/1445/1445/1445%2025) (Nat.mod_lt (v/1445/1445/1445/1445/1445/1445) (by decide)))
      (Alphabet.lastOK (v/1445/1445/1445/1445/1445/1445/2025%2025) (Nat.mod_lt (v/1445/1445/1445/1445/1445/1445/2025) (by decide)))
      hk
    simp only [ite_self] at b
    exact b
  · exact end_bound (k := k) (m 5160)
      (Alphabet.lastOK (v/1445/1445/1445/1445/1445/1445/2025/2025%2025) (Nat.mod_lt (v/1445/1445/1445/1445/1445/1445/2025/2025) (by decide)))
      (Alphabet.guardOK (u/255/255%255) (Nat.mod_lt (u/255/255) (by decide)))
      (by omega)

theorem digit_limit (m : Mem) (u v i : ℕ) (hi : i < 47) :
    (extractByte (seq1 m u v (alignToDword (digitAt i))) (byteOffset (digitAt i))).toNat ≤
      limit i := by
  have pos : (digitAt i).toNat = 5120+i := by
    rw [digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have off : byteOffset (digitAt i) = i%8 := by rw [byteOffset_eq,pos]; omega
  have al : alignToDword (digitAt i) = BitVec.ofNat 64 (5120+8*(i/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, pos, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 5120 + 8 * (i / 8) < 2^64)]
    omega
  rw [al,off]
  have b := seq_limit m u v (i/8) (i%8) (by omega) (by omega)
  rw [show 8*(i/8)+i%8 = i by omega] at b
  exact b

theorem decoder_limit {s : MachineState} (base : s.getReg .x2 = 0x18d0)
    (cs : FieldConstants s) (i : ℕ) (hi : i < 47) :
    ((decode s).getByte (digitAt i)).toNat ≤ limit i := by
  have lo : (alignToDword (digitAt i)).toNat < 5168 := by
    rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have c := cs.keep (t := pre s) (fun q h => pre_frame base q (.inr h))
  rw [MachineState.getByte,after_frame base _ lo,MachineState.getMem,
    Fields.collect 0x16dc (pre s) c.alphabet c.divisor]
  exact digit_limit _ _ _ i hi

#print axioms seq_limit
#print axioms digit_limit
#print axioms decoder_limit
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
