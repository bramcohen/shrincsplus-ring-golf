import SuffixBankLayout
import InputLayout2752
import Alias29Query
import Alias29StartBase

/-! §3.4. Store each row as 436 aligned RV64 words. The verifier loader
can place the bank after any whole number of words of unrelated data. -/

namespace Alias29.U2752.SuffixBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Rank.WordScan (Table build lookup table_ok)
open Uniform2753.CountScreen (Digits)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {k : Nat}

def addr (base j : Nat) := base + 3488*j

/-- Serialize each count in little-endian order. -/
def encode (bank : Vector Table k) : List Byte :=
  List.ofFn fun p : Fin (3488*k) =>
    let row := bank[p.val / 3488]'(by omega)
    extractByte (row[(p.val % 3488) / 8]'(by omega)) (p.val % 8)

theorem length (bank : Vector Table k) : (encode bank).length = 3488*k := by
  simp only [encode, List.length_ofFn]

theorem bytes : (encode tables).length = 83712 := length tables

theorem read (bank : Vector Table k) (j i b : Nat) (hj : j < k) (hi : i < 436) (hb : b < 8) :
    (encode bank)[3488*j + (8*i+b)]'(by rw [length]; omega) = extractByte bank[j][i] b := by
  simp only [encode, List.getElem_ofFn]
  simp only [show (3488*j + (8*i+b)) / 3488 = j by omega,
    show (3488*j + (8*i+b)) % 3488 / 8 = i by omega,
    show (3488*j + (8*i+b)) % 8 = b by omega]

attribute [local irreducible] encode

structure Stored (s : MachineState) (base : Nat) (t : Table) : Prop where
  aligned : base % 8 = 0
  fits : base + 8*436 ≤ MEMORY_BYTES
  word : ∀ i (hi : i < 436), s.getMem (BitVec.ofNat 64 (base + 8*i)) = t[i]

structure Present (s : MachineState) (base : Nat) (bank : Vector Table k) : Prop where
  above : 0x38d0 ≤ base
  fits : base + 3488*k ≤ MEMORY_BYTES
  stored : ∀ j (hj : j < k), Stored s (addr base j) bank[j]

variable {s u : MachineState} {base : Nat} {bank : Vector Table k} {t : Table}

theorem Stored.valid (h : Stored s base t) (i : Nat) (hi : i < 436) :
    accessValid (BitVec.ofNat 64 (base + 8*i)) 8 = true := by
  have fit := h.fits
  have align := h.aligned
  unfold MEMORY_BYTES at fit
  have exactAddr := bv_ofNat_toNat_of_lt (show base + 8*i < 2^64 by omega)
  apply accessValid_of_nat
  · unfold MEMORY_BYTES
    rw [exactAddr]
    omega
  · rw [exactAddr]
    omega

/-- Changing low scratch or any other memory outside the bank leaves
all rows usable. -/
theorem Present.keep (h : Present s base bank)
    (same : ∀ a : Word, base ≤ a.toNat → a.toNat < base + 3488*k →
      u.getMem a = s.getMem a) :
    Present u base bank := by
  refine ⟨h.above, h.fits, ?_⟩
  intro j hj
  have row := h.stored j hj
  refine ⟨row.aligned, row.fits, ?_⟩
  intro i hi
  have fit := h.fits
  unfold MEMORY_BYTES at fit
  rw [← row.word i hi, same]
  all_goals unfold addr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem ofBytes (fit : base + 3488*k ≤ MEMORY_BYTES) (align : base % 8 = 0)
    (load : ∀ n (hn : n < (encode bank).length),
      s.getByte (BitVec.ofNat 64 (base + n)) = (encode bank)[n])
    (j : Nat) (hj : j < k) : Stored s (addr base j) bank[j] := by
  unfold addr
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  unfold MEMORY_BYTES at fit
  have ptr := bv_ofNat_toNat_of_lt (show base + 3488*j < 2^64 by omega)
  have byte (b : Nat) (hb : b < 8) :
      extractByte (s.getMem (BitVec.ofNat 64 (base + 3488*j + 8*i))) b =
        extractByte bank[j][i] b := by
    have got := getByte_aligned_eq s (BitVec.ofNat 64 (base + 3488*j)) (by rw [ptr]; omega)
      i b hb (by rw [ptr]; omega)
    rw [ptr, bv_ofNat_add, Nat.add_assoc, load _ (by rw [length]; omega),
      read bank j i b hj hi hb] at got
    exact got.symm
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  have h := congrArg (fun x : Byte => x.getLsbD (m%8)) (byte (m/8) (by omega))
  simp only [extractByte_getLsbD, Nat.mod_lt m (by decide : 0 < 8), decide_true, Bool.true_and,
    show m / 8 * 8 + m % 8 = m by omega] at h
  exact h

theorem initial (kg sg vf : Image) (input : Input size .verify)
    (limit : vf.byteSize < MAX_PROGRAM_BYTES) (before after : List Byte)
    (placed : vf.data = before ++ encode bank ++ after) (align : before.length % 8 = 0) :
    Present (initialState (submission kg sg vf) .verify input) (dataBase vf + before.length) bank := by
  have fit := dataBase_add_length_le vf limit
  have len : vf.data.length = before.length + 3488*k + after.length := by
    rw [placed, List.length_append, List.length_append, length]
  have ok : dataBase vf + before.length + 3488*k ≤ MEMORY_BYTES := by omega
  refine ⟨?_, ok, ofBytes ok (by have := dataBase_aligned vf; omega) ?_⟩
  · unfold dataBase MEMORY_BYTES
    unfold Image.byteSize MAX_PROGRAM_BYTES at limit
    omega
  · intro i hi
    rw [length] at hi
    have index : before.length + i < vf.data.length := by omega
    have get : (initialState (submission kg sg vf) .verify input).getByte
        (BitVec.ofNat 64 (dataBase vf + (before.length + i))) = vf.data[before.length+i] :=
      (loaded (kg:=kg) (sg:=sg) (vf:=vf) .verify input limit).data _ index
    rw [Nat.add_assoc, get]
    simp only [placed, List.getElem_append_left (by rw [List.length_append, length]; omega :
      before.length + i < (before ++ encode bank).length),
      List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable {l : Fin 4} {r : Bool} {d n : Nat} {w : Digits n}

/-- The actual table used by the word decoder at any depth. -/
theorem Present.atRef (h : Present s base tables) (ref : Ref l r d w) :
    Stored s (addr base (slot l r d)) (build w).table := by
  rw [← ref.index]
  exact h.stored _ _

/-- The indexed word is the exact mathematical count for that suffix. -/
theorem Present.count (h : Present s base tables) (ref : Ref l r d w)
    (i : Word) (hi : i.toNat < 436) :
    (s.getMem (BitVec.ofNat 64 (addr base (slot l r d) + 8 * i.toNat))).toNat =
      (Uniform2752.Rank.words w i.toNat).card := by
  rw [(h.atRef ref).word _ hi, ← table_ok ref.fits i hi, lookup, dif_pos hi]

#print axioms length
#print axioms bytes
#print axioms read
#print axioms Stored.valid
#print axioms Present.keep
#print axioms initial
#print axioms Present.atRef
#print axioms Present.count
end Alias29.U2752.SuffixBank
