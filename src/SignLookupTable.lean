import LegacyImages2752
import Alias29HotData

/-! The 2,752-byte signer's lookup table after loading both input buffers. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images (At lut)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (alignToDword_toNat)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/-- The low key and message writes leave the entire payload intact. -/
theorem initial_data (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 0xff6000 image.data := by
  obtain ⟨sk, msg⟩ := input
  have hb : 0xff6000 + image.data.length + 8 < 2^64 := by rw [data_length]; decide
  have hc : 0xff6000 + image.data.length < 2^64 := by omega
  have h := At.loaded initialMachine 0xff6000 image.data (by decide) hb
  have hs := h.writeLow hc 0 32 sk (by decide)
  have hm := hs.writeLow hc 48 32 msg (by decide)
  have db : dataBase (legacy2752.image .sign) = 0xff6000 := base_eq
  unfold initialState
  simp only [db]
  exact hm

def dataBlock (x : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin 256 => BitVec.ofNat 8 (x >>> (8 * i.val))

theorem dataBlock_get (xs : List Nat) (b j : Nat) (hb : b < xs.length) (hj : j < 256) :
    (xs.flatMap dataBlock)[256*b+j]? = some (BitVec.ofNat 8 (xs[b] >>> (8*j))) := by
  induction xs generalizing b with
  | nil => simp at hb
  | cons x xs ih =>
    have len : (dataBlock x).length = 256 := List.length_ofFn
    simp only [List.length_cons] at hb
    rw [List.flatMap_cons]
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega),
        dataBlock, List.getElem?_ofFn, dif_pos hj]
      rfl
    | succ b =>
      rw [List.getElem?_append_right (by omega), len,
        show 256*(b+1)+j-256 = 256*b+j by omega, ih _ (by omega)]
      rfl

/-- Compare 64 little-endian words per 256-byte block, stopping after
17 words in the last block. Extracting any byte then gives the same
byte as indexing the uncompressed table. -/
private theorem prefix_of_words (xs : List Nat)
    (size : 83 ≤ xs.length)
    (words : ∀ b : Nat, ∀ hb : b < 83, ∀ k : Nat, k < 64 → 64*b+k < 5265 →
      BitVec.ofNat 32 (xs[b]'(Nat.lt_of_lt_of_le hb size) >>> (32*k)) =
        BitVec.ofNat 32 (Alias29.Images.lutWord (64*b+k)))
    (len : (xs.flatMap dataBlock).length = 40960) :
    (xs.flatMap dataBlock).take 21060 = lut := by
  unfold lut
  apply List.ext_getElem
  · rw [List.length_take, List.length_ofFn, len]; rfl
  intro i hi hi'
  rw [List.length_ofFn] at hi'
  have w := words (i/256) (by omega) (i/4%64) (by omega) (by omega)
  rw [show 64*(i/256)+i/4%64 = i/4 by omega] at w
  have h := dataBlock_get xs (i/256) (i%256) (by omega) (by omega)
  rw [show 256*(i/256)+i%256=i by omega, List.getElem?_eq_getElem (by omega)] at h
  rw [List.getElem_take, Option.some.inj h, List.getElem_ofFn, ← w]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
    hj, decide_true, Bool.true_and, show 8*(i%4)+j < 32 by omega]
  rw [show 8*(i%256)+j = 32*(i/4%64)+(8*(i%4)+j) by omega]

/-- Infer the block list directly from the signer's image in `data_length`. -/
theorem lut_prefix : image.data.take 21060 = lut := by
  refine prefix_of_words _ ?_ ?_ data_length
  · decide
  · decide +kernel

/-- The lookup premise of `TargetReady` holds for every loaded signing input. -/
theorem initial_table (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Alias29.Images.Hot.Table (initialState legacy2752 .sign input) := by
  apply Alias29.Images.Hot.table_load
  have h := initial_data input
  rw [← List.take_append_drop 21060 image.data, lut_prefix] at h
  exact h.left

/-- Transfer the table to a later state by preserving only its containing
doublewords. The last word occupies the lower half of its doubleword. -/
theorem initial_table_of_frame (input : ShrincsGolf.Input legacy2752.sizes .sign)
    {s : MachineState} (keep : ∀ a : Word, 0xff6000 ≤ a.toNat → a.toNat < 0xff6000 + 21060 →
      a.toNat % 8 = 0 → s.getMem a = (initialState legacy2752 .sign input).getMem a) :
    Alias29.Images.Hot.Table s := by
  intro i hi
  refine Eq.trans ?_ (initial_table input i hi)
  unfold MachineState.getWord32
  rw [keep] <;> rw [alignToDword_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)] <;> omega

#print axioms initial_table
#print axioms initial_table_of_frame
end Alias29.U2752.Signer.Scan
