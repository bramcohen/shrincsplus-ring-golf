import SignLogRingDigits2752
import Uniform2754CallsTrace
import SignLogRingDecode2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields (merge4 nib)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def four (x : Word) (k : ℕ) : BitVec 8 := nib (x >>> (4*k))

theorem ordinary_bytes (old x y : Word) (i : ℕ) (hi : i < 8) :
    extractByte (merge4 (merge4 old x 0 false) y 4 false) i =
      if i < 4 then four x i else four y (i-4) := by
  interval_cases i <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;>
    rw [extractByte_getLsbD] <;> interval_cases b <;>
    simp [merge4,replaceByte,four,nib]

theorem end_bytes (old x y : Word) (i : ℕ) (hi : i < 7) :
    extractByte (merge4 (merge4 old y 4 true) x 0 false) i =
      if i < 4 then four x i else if i < 6 then four y (i-4)
      else ((y >>> (8:Nat)) &&& 31#64).truncate 8 := by
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;>
    rw [extractByte_getLsbD] <;> interval_cases b <;>
    simp [merge4,replaceByte,four,nib]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.Fields (merge4 nib)
open Uniform2754.Calls (cap)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def unpack (a i : ℕ) : Word := (BitVec.ofNat 16 (Alphabet.word a i)).zeroExtend 64

theorem unpack_nat (a i : ℕ) : (unpack a i).toNat = Alphabet.word a i := by
  have small : Alphabet.word a i < 2^16 := Nat.mod_lt _ (by decide : 0 < 65536)
  rw [unpack,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by omega)]

theorem four_nat (a i k : ℕ) :
    (four (unpack a i) k).toNat = Alphabet.digit (Alphabet.word a i) k := by
  rw [four,nib,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.toNat_ushiftRight,unpack_nat,Nat.shiftRight_eq_div_pow,pow_mul]
  have mask (z : ℕ) : z &&& (15#64).toNat = z%16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [mask,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem guard_nat (a i : ℕ) :
    (((unpack a i >>> (8:Nat)) &&& 31#64).truncate 8).toNat ≤ Alphabet.word a i / 256 := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.toNat_ushiftRight,unpack_nat,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_le _ _).trans Nat.and_le_left

variable {a b i j c d p q k : ℕ}

theorem valid_four (ok : Alphabet.valid c p (Alphabet.word a i)) (hk : k < 4) :
    (four (unpack a i) k).toNat ≤ c := by
  rw [four_nat]
  obtain ⟨h0,h1,h2,h3,_⟩ := ok
  interval_cases k <;> assumption

def limit (i : ℕ) := if i = 46 then 22 else cap i

theorem group_bound (old : Word) (x : Alphabet.valid c p (Alphabet.word a i))
    (y : Alphabet.valid d q (Alphabet.word b j)) (hk : k < 8) :
    (extractByte (merge4 (merge4 old (unpack a i) 0 false) (unpack b j) 4 false) k).toNat ≤
      if k < 4 then c else d := by
  rw [ordinary_bytes _ _ _ _ hk]
  split
  · exact valid_four x (by omega)
  · exact valid_four y (by omega)

theorem end_bound (old : Word) (x : Alphabet.valid 7 12 (Alphabet.word a i))
    (y : Alphabet.validGuard (Alphabet.word b j)) (hk : k < 7) :
    (extractByte (merge4 (merge4 old (unpack b j) 4 true) (unpack a i) 0 false) k).toNat ≤
      limit (40+k) := by
  rw [end_bytes _ _ _ _ hk]
  split
  next small =>
    rw [show limit (40+k) = 7 by unfold limit cap;split_ifs <;> omega]
    exact valid_four x small
  next big =>
    obtain ⟨h0,h1,h2,_⟩ := y
    split
    next low =>
      rw [four_nat]
      obtain rfl|rfl : k = 4 ∨ k = 5 := by omega
      · exact h0
      · exact h1.trans (by decide : 13 ≤ 35)
    next high =>
      rw [show k = 6 by omega]
      exact (guard_nat b j).trans h2
end
section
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
    rw [alignToDword_toNat,pos,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5120+8*(i/8) < 2^64 by omega)]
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
end
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
