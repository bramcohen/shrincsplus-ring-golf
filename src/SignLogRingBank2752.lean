import SignMenuDigits2752
import Alias29FieldWide

/-! Loaded alphabet and radix for the paid decoder. Check the
windows separately. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

private theorem bank_skip (n : Nat) (xs : List Nat) :
    (xs.flatMap dataBlock).drop (n*256) = (xs.drop n).flatMap dataBlock := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have len : (dataBlock x).length = 256 := List.length_ofFn
      have first : ((dataBlock x) ++ xs.flatMap dataBlock).drop 256 = xs.flatMap dataBlock := by
        rw [← len,List.drop_left]
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,first,ih,List.drop_succ_cons]

private theorem loaded_window (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (n offset len : ℕ) (xs : List (BitVec 8)) (room : n*256+offset ≤ 40960)
    (eq : ((image.data.drop (n*256)).drop offset).take len = xs) :
    At (initialState legacy2752 .sign input) (0xff6000+(n*256+offset)) xs := by
  have h := initial_data input
  rw [← List.take_append_drop (n*256+offset) image.data] at h
  have p := h.right
  rw [List.length_take,data_length,Nat.min_eq_left room,
    ← List.take_append_drop len (image.data.drop (n*256+offset))] at p
  have first := p.left
  rw [List.drop_drop] at eq
  rw [eq] at first
  exact first

private theorem bank_second (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 16761342 (unpack 8 510 Alphabet.second) := by
  apply loaded_window input 97 254 510 _ (by decide)
  refine (congrArg (fun xs : List (BitVec 8) => (xs.drop 254).take 510) (bank_skip 97 _)).trans ?_
  decide +kernel

private theorem bank_middle (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 16761852 (unpack 8 2890 Alphabet.middle) := by
  apply loaded_window input 99 252 2890 _ (by decide)
  refine (congrArg (fun xs : List (BitVec 8) => (xs.drop 252).take 2890) (bank_skip 99 _)).trans ?_
  decide +kernel

private theorem bank_last (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 16764742 (unpack 8 4050 Alphabet.last) := by
  apply loaded_window input 111 70 4050 _ (by decide)
  refine (congrArg (fun xs : List (BitVec 8) => (xs.drop 70).take 4050) (bank_skip 111 _)).trans ?_
  decide +kernel

private theorem bank_guard (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 16768792 (unpack 8 510 Alphabet.guard) := by
  apply loaded_window input 127 24 510 _ (by decide)
  refine (congrArg (fun xs : List (BitVec 8) => (xs.drop 24).take 510) (bank_skip 127 _)).trans ?_
  decide +kernel

private theorem bank_radix (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    At (initialState legacy2752 .sign input) 16776328 (unpack 8 8 274941996890625) := by
  apply loaded_window input 156 136 8 _ (by decide)
  refine (congrArg (fun xs : List (BitVec 8) => (xs.drop 136).take 8) (bank_skip 156 _)).trans ?_
  decide +kernel

theorem loaded_bank (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Fields.Bank (initialState legacy2752 .sign input) :=
  ⟨Top.initial input,packedHalf (n := 255) (bank_second input) (by decide) (by decide),
    packedHalf (n := 1445) (bank_middle input) (by decide) (by decide),
    packedHalf (n := 2025) (bank_last input) (by decide) (by decide),
    packedHalf (n := 255) (bank_guard input) (by decide) (by decide)⟩

theorem loaded_radix (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    (initialState legacy2752 .sign input).getMem 16776328 = Fields.radix := by
  refine word64 _ 16776328 Fields.radix (by decide) (by decide) ?_
  intro j hj
  rw [bank_radix input j (by rw [unpack_len]; exact hj)]
  interval_cases j <;> rfl

#print axioms bank_skip
#print axioms loaded_window
#print axioms bank_second
#print axioms bank_middle
#print axioms bank_last
#print axioms bank_guard
#print axioms bank_radix
#print axioms loaded_bank
#print axioms loaded_radix
end Alias29.U2752.Signer.Scan.Stores.Menu
