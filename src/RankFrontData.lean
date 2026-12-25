import SuffixBankSplit

/-! §3.4. One data layout for a four-layer split decoder. Place four
32-byte locator records and four 352-byte descriptor streams just before
the shared suffix bank at the very end of memory. Every descriptor is
a byte pointer followed by a width. It points at the tail AFTER the
current digit. Shorter streams end with one unused pair of zero words. -/

namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752
open Uniform2753.CountScreen (Digits)
open SuffixBank
set_option autoImplicit false

def start : Nat := 0xfeb300
def bank : Nat := 0xfeb900
def output : Nat := 0x4000
def locator (l : Fin 4) := start + 32*l.val
def desc (l : Fin 4) := start + 128 + 352*l.val

def header (l : Fin 4) (j : Nat) : Word :=
  match j with
  | 0 => RankTests.scaled VerifyPlan.candidate l
  | 1 => BitVec.ofNat 64 (addr bank (slot l false 0))
  | 2 => BitVec.ofNat 64 (addr bank (slot l true 0))
  | _ => BitVec.ofNat 64 (desc l)

private def pair (l : Fin 4) (r : Bool) (d w j : Nat) : Word :=
  if j = 0 then BitVec.ofNat 64 (addr bank (slot l r (d+1)))
  else BitVec.ofNat 64 w

def digit (l : Fin 4) (i j : Nat) : Word :=
  if hi : i < first l then
    pair l false i (Rank.left (widths l) ⟨i,hi⟩) j
  else if hr : i - first l < second l then
    pair l true (i-first l) (Rank.right (widths l) ⟨_,hr⟩) j
  else 0

def control (i : Nat) : Word :=
  if h : i < 16 then header ⟨i/4,by omega⟩ (i%4)
  else if h : i < 192 then digit ⟨(i-16)/44,by omega⟩ ((i-16)%44/2) (i%2)
  else 0

def controls : List Byte :=
  List.ofFn fun b : Fin 1536 => extractByte (control (b.val/8)) (b.val%8)

theorem control_size : controls.length = 1536 := by rw [controls, List.length_ofFn]

theorem byte_at (i j : Nat) (hi : i < 192) (hj : j < 8) :
    controls[8*i+j]'(by rw [control_size]; omega) = extractByte (control i) j := by
  simp only [controls, List.getElem_ofFn, show (8*i+j)/8 = i by omega,
    show (8*i+j)%8 = j by omega]

attribute [local irreducible] controls encode

def data := controls ++ encode tables

theorem bytes : data.length = 85248 ∧ start + data.length = MEMORY_BYTES ∧
    bank = start + controls.length := by
  rw [data, List.length_append, control_size, SuffixBank.bytes]
  decide

/-- The product scan, division and both digit scans may use these data. -/
structure Loaded (s : MachineState) : Prop where
  present : Present s bank tables
  words : ∀ i < 192, s.getMem (BitVec.ofNat 64 (start + 8*i)) = control i

variable {s t : MachineState}

theorem Loaded.keep (h : Loaded s)
    (same : ∀ a : Word, start ≤ a.toNat → a.toNat < MEMORY_BYTES → t.getMem a = s.getMem a) :
    Loaded t := by
  refine ⟨h.present.keep (fun a ha hb => same a (le_trans (by decide : start ≤ bank) ha)
    (lt_of_lt_of_le hb (by decide))), ?_⟩
  intro i hi
  rw [← h.words i hi, same]
  all_goals simp only [start, MEMORY_BYTES]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem Loaded.locate (h : Loaded s) (l : Fin 4) (j : Nat) (hj : j < 4) :
    s.getMem (BitVec.ofNat 64 (locator l + 8*j)) = header l j := by
  rw [show locator l + 8*j = start + 8*(4*l.val + j) by unfold locator; omega,
    h.words _ (by omega), control, dif_pos (by omega),
    show (4*l.val+j)%4 = j by omega]
  exact congrArg (fun k => header k j) (Fin.ext (by simp only; omega))

theorem Loaded.atDigit (h : Loaded s) (l : Fin 4) (i j : Nat) (hi : i < 22) (hj : j < 2) :
    s.getMem (BitVec.ofNat 64 (desc l + 16*i + 8*j)) = digit l i j := by
  let p := 16 + 44*l.val + 2*i + j
  rw [show desc l + 16*i + 8*j = start + 8*p by unfold desc p; omega,
    h.words _ (by unfold p; omega), control, dif_neg (by unfold p; omega),
    dif_pos (by unfold p; omega)]
  have a : (p-16)/44 = l.val := by unfold p; omega
  have b : (p-16)%44/2 = i := by unfold p; omega
  have c : p%2 = j := by unfold p; omega
  exact congrArg (fun k => digit k _ _) (Fin.ext a) |>.trans (by rw [b,c])

/-- A full half-stream with no unchecked pointer or width fields. -/
def Pairs (s : MachineState) (l : Fin 4) (r : Bool) (base : Nat) {n : Nat} (w : Digits n) :=
  ∀ i : Fin n, s.getMem (BitVec.ofNat 64 (base + 16*i.val)) =
      BitVec.ofNat 64 (addr bank (slot l r (i.val+1))) ∧
    (s.getMem (BitVec.ofNat 64 (base + 16*i.val + 8))).toNat = w i

theorem Loaded.left (h : Loaded s) (l : Fin 4) :
    Pairs s l false (desc l) (Rank.left (widths l)) := by
  intro i
  have small : i.val < 22 := by have := (shape l).2.1; omega
  have read (j : Nat) (hj : j < 2) := h.atDigit l i.val j small hj
  have bound := (SuffixBank.left l).fits.width i
  have lo := read 0 (by decide)
  have hi := read 1 (by decide)
  rw [digit, dif_pos i.isLt] at lo hi
  exact ⟨lo, (congrArg BitVec.toNat hi).trans (bv_ofNat_toNat_of_lt
    (bound.trans_lt (by decide : 54 < 2^64)))⟩

theorem Loaded.right (h : Loaded s) (l : Fin 4) :
    Pairs s l true (desc l + 16*first l) (Rank.right (widths l)) := by
  intro i
  obtain ⟨_,a,b,_⟩ := shape l
  have read (j : Nat) (hj : j < 2) :
      s.getMem (BitVec.ofNat 64 (desc l + 16*first l + 16*i.val + 8*j)) =
      pair l true i.val (Rank.right (widths l) i) j := by
    rw [show desc l + 16*first l + 16*i.val = desc l + 16*(first l + i.val) by omega,
      h.atDigit _ _ _ (by omega) hj, digit, dif_neg (by omega)]
    simp only [Nat.add_sub_cancel_left, dif_pos i.isLt]
  have bound := (SuffixBank.right l).fits.width i
  exact ⟨read 0 (by decide), (congrArg BitVec.toNat (read 1 (by decide))).trans
    (bv_ofNat_toNat_of_lt (bound.trans_lt (by decide : 54 < 2^64)))⟩

#print axioms bytes
#print axioms Loaded.keep
#print axioms Loaded.locate
#print axioms Loaded.left
#print axioms Loaded.right
end Alias29.U2752.RankFront
