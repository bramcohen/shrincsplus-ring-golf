import SignTargetOffer2752
import SignRouteTipExtra

/-! Low header bits and tree indices for the lower tip requests. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Alias29.U2752.MaskClasses
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_mk)
open Uniform2752.Reuse.Mask (Addr treeAddr treeAddr_suffix treeAddr_top)
open Uniform2752.Digest (Place)
open Attached (Layer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def level : Layer → ℕ
  | .ht2 => 2
  | .ht1 => 1
  | .ht0 => 0

def treeNo (p : Place) : Layer → ℕ
  | .ht2 => p.2.2.2.val
  | .ht1 => p.2.2.1.val + 512 * p.2.2.2.val
  | .ht0 => branchNo p

theorem tree_row (p : Place) (l : Layer) :
    treeAddr (level l) (treeNo p l) = some (addr (level l + 1) p) := by
  cases l with
  | ht2 => exact treeAddr_top p.2.2.2
  | ht1 => exact treeAddr_suffix p.2.2
  | ht0 => exact branch_addr p

theorem lower_words (p : Place) (l : Layer) (w : ℕ → Word) (k : ℕ)
    (kind : k = 1 ∨ k = 9 ∨ k = 2)
    (header : (w 0).toNat % 2^16 = 256*k + 4096*level l)
    (index : (w 1).toNat = treeNo p l) :
    Judge (mkQuery 1 le_rfl w) (addr (level l+1) p) := by
  have low : level l < 3 := by cases l <;> decide
  have ne : (w 0).toNat ≠ 3 := by omega
  have tag : (w 0).toNat % 256 = 0 := by omega
  have idx : (w 0).toNat / 256 % 16 = k := by omega
  have lv : (w 0).toNat / 4096 % 16 = level l := by omega
  have a : (w 0).toNat ≠ 0x80003200 := by omega
  have b : (w 0).toNat % 2^33 ≠ 0x80003a00 := by omega
  have small : level l < 4 := by omega
  constructor
  · rw [query_word 1 (by decide) _ (by decide)]
    exact fun e => ne (congrArg BitVec.toNat e)
  · have cls : htOfKind (classifyQuery (mkQuery 1 le_rfl w)) = treeAddr (level l) (treeNo p l) := by
      rw [classify_mk _ ne]
      rcases kind with rfl|rfl|rfl <;>
        simp [classifyWords, tag, idx, lv, a, b, small, index, htOfKind]
    rw [row2752,kindRow,cls,tree_row]
    rfl

theorem shift_clear (w : Word) (n : ℕ) (hn : 16 ≤ n) :
    (w <<< n).toNat % 2^16 = 0 := by
  rw [BitVec.toNat_shiftLeft, Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ (2:ℕ)^64),
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 hn) _)

theorem first_tag (l : Layer) (s : MachineState) :
    (LowerFrames.Packet.tag l s).toNat % 2^16 = 256*1 + 4096*level l := by
  simp only [LowerFrames.Packet.tag, BitVec.toNat_or, Nat.or_mod_two_pow,
    shift_clear _ 40 (by decide),shift_clear _ 41 (by decide),shift_clear _ 42 (by decide),
    Nat.or_zero]
  cases l <;> rfl

theorem second_tag (l : Layer) (s : MachineState) :
    (Attached.Route.LowerCall.Tip.tag (LowerFrames.Packet.tag l s)).toNat % 2^16 =
      256*9 + 4096*level l := by
  have lo := first_tag l s
  have hi : level l < 3 := by cases l <;> decide
  rw [Attached.Route.LowerCall.Tip.tag, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (2048:Word).toNat = 2048 by rfl]
  omega

theorem first_tip (p : Place) (l : Layer) (s : MachineState)
    (idx : (s.getMem 0xb2008).toNat = treeNo p l) :
    Judge (LowerFrames.Packet.query l s) (addr (level l+1) p) :=
  lower_words p l (LowerFrames.Packet.words l s) 1 (.inl rfl) (first_tag l s) idx

theorem second_tip (p : Place) (l : Layer) (s : MachineState) (i : Word) (a : BitVec 256)
    (idx : i.toNat = treeNo p l) :
    Judge (Attached.Route.LowerCall.Tip.query (LowerFrames.Packet.tag l s) i a)
      (addr (level l+1) p) :=
  lower_words p l (Attached.Route.LowerCall.Tip.words (LowerFrames.Packet.tag l s) i a)
    9 (.inr (.inl rfl)) (second_tag l s) idx

end
end Alias29.U2752.Signer.Scan.TargetStages
