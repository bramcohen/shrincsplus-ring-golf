import SignOfferUpperCode
import SignOfferZero

/-! The three upper signer rows have the same 11-digit left half.
Only HT3 has a narrow first digit, so its left count is loaded from
the row 4,096 bytes past the ordinary 43-way counts. -/
namespace Alias29.U2752.Signer.UpperDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OfferUpper (Level)
open OfferZero (program region at_region Kept pair)
open Uniform2752
open Uniform2752.CountScreen (layer newNX counts unrank)
open Rank (ways half)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def base : Level → Nat
  | .one => 0x10000 | .two => 0x28000 | .three => 0x10000
def width : Level → Nat
  | .one => 43 | .two => 54 | .three => 43
def rightN : Level → Nat
  | .one => 11 | .two => 10 | .three => 11
def total : Level → Nat
  | .one => 396 | .two => 434 | .three => 397
def leftBase : Level → Nat
  | .one => 0x10000 | .two => 0x28000 | .three => 0x11000

def screenPC : Level → Word
  | .one => 0x27f8 | .two => 0x2dc0 | .three => 0x3324

def ptr (b n j : Nat) := BitVec.ofNat 64 (b+512+n*8192+j*8)

def widths : (l : Level) → Fin (11+rightN l) → Nat
  | .one => (layer 1).widths
  | .two => (layer 2).widths
  | .three => (layer 3).widths

def left (l : Level) := Rank.left (m := 11) (n := rightN l) (widths l)
def right (l : Level) := Rank.right (m := 11) (n := rightN l) (widths l)
def lcount (l : Level) (j : Nat) := ways (left l) j
def rcount (l : Level) (j : Nat) := ways (right l) j
def block (l : Level) (j : Nat) := lcount l j * rcount l (total l-j)
def selected (l : Level) (r : Nat) := Rank.seek (block l) (total l+1) r

def digits (l : Level) (j v : Nat) : Fin (11+rightN l) → Nat :=
  let q := rcount l (total l-j)
  Fin.append (half (left l) j (v/q)) (half (right l) (total l-j) (v%q))

def Output (l : Level) (s : MachineState) (r : Nat) : Prop :=
  ∀ i, (s.getMem (BitVec.ofNat 64 (0x42000+i.val*8))).toNat = unrank (layer l.idx) r i

structure Filled (l : Level) (s t : MachineState) : Prop where
  pc : t.pc = screenPC l
  returnPC : t.getReg .x1 = screenPC l
  frame : t.getReg .x2 = s.getReg .x2
  link : t.getReg .x31 = s.getReg .x31
  finish : t.getReg .x13 = BitVec.ofNat 64 (0x42000+8*(11+rightN l))
  remaining : t.getReg .x14 = 0
  mem : ∀ a : Word, a.toNat < 0x42000 ∨ 0x42000+8*(11+rightN l) ≤ a.toNat →
    t.getMem a = s.getMem a

def limit (b : Nat) := if b = 0x10000 then 397 else 435

def Ordinary (b w : Nat) (s : MachineState) : Prop :=
  ∀ n, n ≤ 11 → ∀ j, j ≤ limit b →
    (s.getMem (ptr b n j)).toNat = ways (fun _ : Fin n => w) j

structure Table (l : Level) (s : MachineState) : Prop where
  ordinary : Ordinary (base l) (width l) s
  narrow : l = .three → ∀ j, j ≤ total l → (s.getMem (ptr (leftBase l) 11 j)).toNat = lcount l j

/-- Shared two-half ABI. The width at position zero may differ. -/
def Half : Prop :=
  ∀ (b w : Nat), (b = 0x10000 ∨ b = 0x28000) →
    ∀ (s : MachineState) (n sum rank out : Nat) (ws : Fin n → Nat),
    (∀ i : Fin n, 0 < i.val → ws i = w) →
    n ≤ 11 → 0 < n → sum ≤ limit b → rank < ways ws sum → rank < 2^64 →
    0x42000 ≤ out → out + 8*n ≤ 0x420b0 → out % 8 = 0 →
    Ordinary b w s → s.pc = 0x20b0 → s.getReg .x10 = BitVec.ofNat 64 rank →
    s.getReg .x11 = ptr b n sum → s.getReg .x13 = BitVec.ofNat 64 out →
    s.getReg .x14 = BitVec.ofNat 64 n → (s.getReg .x1).toNat % 2 = 0 →
    ∃ t k c, Steps program s k c t ∧ c ≤ 10*n + 5*sum + 2 ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half ws sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r)

variable {s t : MachineState} {l : Level} {n j r b : Nat}

theorem geometry (l : Level) : total l ≤ 435 ∧ 0 < rightN l ∧ rightN l ≤ 11 ∧
    (base l = 0x10000 ∨ base l = 0x28000) ∧ leftBase l ≤ 0x28000 ∧
    leftBase l % 8 = 0 := by cases l <;> decide

theorem total_le (l : Level) : total l ≤ limit (base l) := by cases l <;> decide

theorem left_width (l : Level) : ∀ i : Fin 11, 0 < i.val → left l i = width l := by
  cases l <;> decide +kernel

theorem right_width (l : Level) : right l = fun _ => width l := by
  apply funext
  cases l <;> decide +kernel

theorem Table.keep (tab : Table l s) (keep : Kept s t) : Table l t := by
  constructor
  · intro n hn j hj
    rw [keep.mem]
    exact tab.ordinary n hn j hj
  · intro eq i hi
    rw [keep.mem]
    exact tab.narrow eq i hi

theorem Table.left (tab : Table l s) (hj : j ≤ total l) :
    (s.getMem (ptr (leftBase l) 11 j)).toNat = lcount l j := by
  have small := hj.trans (total_le l)
  cases l with
  | one | two =>
    have e := tab.ordinary 11 (by decide) j small
    exact e
  | three => exact tab.narrow rfl j hj

theorem Table.right (tab : Table l s) (hj : j ≤ limit (base l)) :
    (s.getMem (ptr (base l) (rightN l) j)).toNat = rcount l j := by
  rw [rcount, right_width]
  exact tab.ordinary _ (geometry l).2.2.1 _ hj

theorem ptr_nat (hb : b ≤ 0x28000) (hn : n ≤ 11) (hj : j ≤ 435) :
    (ptr b n j).toNat = b+512+n*8192+j*8 :=
  bv_ofNat_toNat_of_lt (by omega)

theorem ptr_valid (hb : b ≤ 0x28000) (al : b%8 = 0) (hn : n ≤ 11) (hj : j ≤ 435) :
    accessValid (ptr b n j) 8 = true := by
  apply accessValid_of_nat
  · rw [ptr_nat hb hn hj]; unfold MEMORY_BYTES; omega
  · rw [ptr_nat hb hn hj]; omega

open Finset

theorem selected_spec (small : r < newNX l.idx) :
    (selected l r).1 ≤ total l ∧ (selected l r).2 < block l (selected l r).1 ∧
      (∑ i ∈ range (selected l r).1, block l i) + (selected l r).2 = r := by
  have h : (Rank.words (widths l) (total l)).card = newNX l.idx := by
    cases l with
    | one => exact (counts (l:=1) (by decide)).1
    | two => exact (counts (l:=2) (by decide)).1
    | three => exact (counts (l:=3) (by decide)).1
  have e : (∑ i ∈ range (total l + 1), block l i) = newNX l.idx :=
    (Rank.by_sum (m:=11) (n:=rightN l) (widths l) (total l)).symm.trans h
  have spec := Rank.seek_spec (block l) (total l+1) r (by rw [e]; exact small)
  exact ⟨Nat.le_of_lt_succ spec.1,spec.2⟩

theorem right_bound (l : Level) (i : Nat) : rcount l i < 2^63 := by
  rw [rcount,right_width,Rank.ways_eq,Rank.words]
  refine lt_of_le_of_lt (Finset.card_filter_le ..) ?_
  simp only [Uniform2753.CountScreen.box, Fintype.card_piFinset, card_range, prod_const,
    card_univ,Fintype.card_fin]
  cases l <;> decide

theorem output (result : ∀ i, (t.getMem (BitVec.ofNat 64 (0x42000+i.val*8))).toNat =
    digits l (selected l r).1 (selected l r).2 i) : Output l t r := by
  cases l <;> exact result

end Alias29.U2752.Signer.UpperDecode
