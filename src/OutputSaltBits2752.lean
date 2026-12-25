import IssuedSalt2752
import PathMemory2752

/-! §3.2. Project a 92-bit salt onto one aligned destination word.
The two slices can meet in a word. Each replacement takes the current
word as input and changes exactly its own interval. -/

namespace Alias29.U2752.SaltWriter
open RiscvZkvm.Rv64
open Alias29.Contest.SaltWire
open Issued.SplitSalt
set_option autoImplicit false

def lo (r : Salt) := BitVec.ofNat 64 r.val
def hi (r : Salt) := BitVec.ofNat 64 (r.val / 2^64)
def bit (r : Salt) (i : Nat) := (BitVec.ofNat 92 r.val).getLsbD i

/-- Align the source bits, using either one limb or both. -/
def pick (r : Salt) (k : Nat) : Word :=
  if k = 0 then lo r else if k < 64 then
    lo r >>> k ||| hi r <<< (64-k) else hi r >>> (k-64)

private theorem limbs (r : Salt) : (hi r ++ lo r).toNat = r.val := by
  have bound : r.val / 2^64 < 2^64 := by
    have := ZMod.val_lt r
    omega
  rw [hi, lo, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    BitVec.toNat_ofNat, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.div_add_mod]

theorem pick_bit (r : Salt) {k i : Nat} (small : i < 64) (inside : k+i < 92) :
    (pick r k).getLsbD i = bit r (k+i) := by
  simp only [bit, BitVec.getLsbD_ofNat, inside, decide_true, Bool.true_and]
  rw [← limbs r, BitVec.testBit_toNat, BitVec.getLsbD_append]
  unfold pick
  split
  · subst k
    simp [small]
  split
  · rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    split
    · simp [show i < 64-k by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [small, show ¬i < 64-k by omega, show i-(64-k) = k+i-64 by omega]
  · rw [BitVec.getLsbD_ushiftRight, if_neg (by omega), show k-64+i = k+i-64 by omega]

/-- XOR the changed bits back into the word. The two shifts isolate
the low (e-d) bits of the difference and move them to [d,e). -/
def replace (x y : Word) (d e : Nat) : Word :=
  x ^^^ ((((x >>> d) ^^^ y) <<< (64-(e-d))) >>> (64-e))

theorem replace_bit (x y : Word) {d e i : Nat} (lt : d < e) (endAt : e ≤ 64) (small : i < 64) :
    (replace x y d e).getLsbD i =
      if d ≤ i ∧ i < e then y.getLsbD (i-d) else x.getLsbD i := by
  rw [replace, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases low : i < d
  · simp [show 64-e+i < 64-(e-d) by omega, low]
  by_cases high : i < e
  · simp only [show 64-e+i < 64 by omega, show ¬64-e+i < 64-(e-d) by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight, show 64-e+i-(64-(e-d)) = i-d by omega,
      show d+(i-d) = i by omega, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor,
      if_pos (show d ≤ i ∧ i < e by omega)]
  · simp [show ¬64-e+i < 64 by omega, high]

structure Slice where
  pos : Nat
  len : Nat
  src : Nat
  fits : pos + len ≤ 22016
  bound : src + len ≤ 92

namespace Slice
variable (f : Slice)

def words := List.range' (f.pos/64) (PathMemory.span f.pos f.len)
def start (j : Nat) := f.pos - 64*j
def stop (j : Nat) := min 64 (f.pos+f.len - 64*j)
def source (j : Nat) := f.src + (64*j - f.pos)
def update (r : Salt) (j : Nat) (x : Word) :=
  replace x (pick r (f.source j)) (f.start j) (f.stop j)

theorem touched (j : Nat) :
    j ∈ f.words ↔ 0 < f.len ∧ f.pos < 64*j+64 ∧ 64*j < f.pos+f.len := by
  rw [words, List.mem_range']
  simp only [PathMemory.touches_iff, Nat.one_mul]
  constructor
  · rintro ⟨i, ⟨pos, lt⟩, rfl⟩
    omega
  · intro h
    exact ⟨j-f.pos/64, by omega, by omega⟩

theorem bounds {j : Nat} (use : j ∈ f.words) :
    j < 344 ∧ f.start j < f.stop j ∧ f.stop j ≤ 64 ∧
    f.source j + (f.stop j - f.start j) ≤ 92 := by
  rw [touched] at use
  have := f.fits
  have := f.bound
  unfold start stop source
  omega

theorem update_bit (r : Salt) (x : Word) {j i : Nat} (use : j ∈ f.words) (small : i < 64) :
    (f.update r j x).getLsbD i =
      if f.pos ≤ 64*j+i ∧ 64*j+i < f.pos+f.len then bit r (f.src + (64*j+i-f.pos))
      else x.getLsbD i := by
  obtain ⟨_, lt, top, bound⟩ := f.bounds use
  rw [update, replace_bit _ _ lt top small]
  unfold start stop source at *
  split
  · rw [pick_bit r (by omega) (by omega), if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg (by omega)]

end Slice

variable (l : Layout)

def low : Slice := ⟨l.lo, l.low, 0, l.fitLo, by have := l.total; omega⟩
def high : Slice := ⟨l.hi, l.high, l.low, l.fitHi, l.total.le⟩

/-- Word indices in execution order. A shared word occurs twice. -/
def destinations := (low l).words ++ (high l).words

theorem stores : (destinations l).length ≤ 5 := by
  have bound (p n : Nat) : 64 * PathMemory.span p n ≤ n + 126 := by
    unfold PathMemory.span
    split <;> omega
  simp only [destinations, List.length_append, Slice.words, List.length_range', low, high]
  have := bound l.lo l.low
  have := bound l.hi l.high
  have := l.total
  omega

/-- Equality to the codec's restamp, bit by bit, for all physical
orders, including empty fields. -/
theorem restamp_bit (z : Buffer) (r : Salt) {i : Nat} (hi : i < 22016) :
    (l.restamp r z).getLsbD i =
      if l.hi ≤ i ∧ i < l.hi+l.high then bit r (l.low + (i-l.hi))
      else if l.lo ≤ i ∧ i < l.lo+l.low then bit r (i-l.lo)
      else z.getLsbD i := by
  have pieces : l.pieces r =
      ((l.restamp r z).extractLsb' l.lo l.low, (l.restamp r z).extractLsb' l.hi l.high) := by
    have h := l.pieces_join ((l.restamp r z).extractLsb' l.lo l.low)
      ((l.restamp r z).extractLsb' l.hi l.high)
    change l.pieces (l.readSalt (l.put r (l.payload z))) = _ at h
    rwa [l.read_put] at h
  split
  · have h := congrArg (fun a => a.2.getLsbD (i-l.hi)) pieces
    simp only [Layout.pieces, BitVec.getLsbD_extractLsb', show i-l.hi < l.high by omega,
      decide_true, Bool.true_and, show l.hi+(i-l.hi) = i by omega] at h
    exact h.symm
  split
  · have h := congrArg (fun a => a.1.getLsbD (i-l.lo)) pieces
    simp only [Layout.pieces, BitVec.getLsbD_extractLsb', show i-l.lo < l.low by omega,
      decide_true, Bool.true_and, show l.lo+(i-l.lo) = i by omega, Nat.zero_add] at h
    exact h.symm
  exact l.unchanged r z i hi (by omega) (by omega)

#print axioms pick_bit
#print axioms replace_bit
#print axioms Slice.update_bit
#print axioms stores
#print axioms restamp_bit
end Alias29.U2752.SaltWriter
