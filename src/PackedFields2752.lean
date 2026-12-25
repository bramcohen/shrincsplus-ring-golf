import OutputStores2752
import PathExtract2752

/-! §3.2 and §3.7. Pack a strip of variable-width low fields into the
2,752-byte signature. Widths, bit position and all other bits of the
signature are inputs. No widths or offsets are borrowed from the older
wire. The merge plan uses shifts of at most 63, even at word boundaries. -/

namespace Alias29.U2752.Pack.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (packWords unpackWord unpackWord_packWords)
open Alias29.U2754.Images.Format (Digits join)
open PathSlots (radices)
set_option autoImplicit false
set_option exponentiation.threshold 22016

/-- Concatenate fields in increasing bit order. -/
def bits : (ws : List Nat) → Digits (radices ws) → BitVec ws.sum
  | [], _ => 0
  | w::ws, d => (bits ws d.2 ++ BitVec.ofNat w d.1.val).cast (by simp [Nat.add_comm])

theorem bits_nat (ws : List Nat) (d : Digits (radices ws)) :
    (bits ws d).toNat = join (radices ws) d := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Fin (2^w) × Digits (radices ws) at d
    have lo : d.1.val < 2^w := d.1.isLt
    change (bits ws d.2 ++ BitVec.ofNat w d.1.val).toNat = _
    rw [BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt lo, ← Nat.shiftLeft_add_eq_or_of_lt lo, Nat.shiftLeft_eq, ih]
    change _ = d.1.val + 2^w * join (radices ws) d.2
    rw [Nat.mul_comm, Nat.add_comm]

/-- One shifted source limb contributing to an output word. -/
inductive Part where
  | left (x : Word) (n : BitVec 6)
  | right (x : Word) (n : BitVec 6)

def Part.value : Part → Word
  | .left x n => x <<< n.toNat
  | .right x n => x >>> n.toNat

def merge : List Part → Word
  | [] => 0#64
  | a::as => a.value ||| merge as

theorem merge_append (xs ys : List Part) : merge (xs ++ ys) = merge xs ||| merge ys := by
  induction xs with
  | nil => simp [merge]
  | cons x xs ih => simp only [List.cons_append, merge, ih, BitVec.or_assoc]

/-- A limb of at most 64 bits touches zero, one or two aligned words.
The strict second test rules out a right shift by 64. -/
def limb {n : Nat} (p j : Nat) (x : BitVec n) : List Part :=
  if 0 < n ∧ p/64 = j then [.left (x.setWidth 64) (BitVec.ofNat 6 (p%64))]
  else if 64 < p%64 + n ∧ p/64 + 1 = j then
    [.right (x.setWidth 64) (BitVec.ofNat 6 (64-p%64))]
  else []

variable {n i : Nat}

private theorem limb_bit (p j : Nat) (x : BitVec n) (hn : n ≤ 64) (hi : i < 64) :
    (merge (limb p j x)).getLsbD i =
      if p ≤ 64*j+i then x.getLsbD (64*j+i-p) else false := by
  unfold limb
  split
  · rename_i h
    simp only [merge, BitVec.or_zero, Part.value, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show p%64 < 2^6 by omega), BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
      show i-p%64 < 64 by omega]
    split
    · rename_i hle
      simp [show ¬i < p%64 by omega, show i-p%64 = 64*j+i-p by omega]
    · simp [show i < p%64 by omega]
  split
  · rename_i h
    simp only [merge, BitVec.or_zero, Part.value, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 64-p%64 < 2^6 by omega), BitVec.getLsbD_ushiftRight,
      show 64-p%64+i = 64*j+i-p by omega, if_pos (show p ≤ 64*j+i by omega),
      BitVec.getLsbD_setWidth]
    by_cases b : 64*j+i-p < 64
    · simp [b]
    · simp [BitVec.getLsbD_of_ge x _ (show n ≤ 64*j+i-p by omega)]
  simp only [merge, BitVec.getLsbD_zero]
  split
  · exact (BitVec.getLsbD_of_ge x (64*j+i-p) (by omega)).symm
  · rfl

/-- Low limb first. A 128-bit field can intersect three output words. -/
def field {n : Nat} (p j : Nat) (x : BitVec n) :=
  limb p j (x.extractLsb' 0 (min n 64)) ++ limb (p+64) j (x.extractLsb' 64 (n-64))

theorem field_bit (p j : Nat) (x : BitVec n) (hn : n ≤ 128) (hi : i < 64) :
    (merge (field p j x)).getLsbD i =
      if p ≤ 64*j+i then x.getLsbD (64*j+i-p) else false := by
  rw [field, merge_append, BitVec.getLsbD_or, limb_bit _ _ _ (by omega) hi,
    limb_bit _ _ _ (by omega) hi]
  by_cases b : p ≤ 64*j+i
  · rw [if_pos b, if_pos b, BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases fits : 64*j+i-p < n
    · by_cases h : p+64 ≤ 64*j+i
      · simp only [if_pos h, BitVec.getLsbD_extractLsb',
          show ¬64*j+i-p < min n 64 by omega, show 64*j+i-(p+64) < n-64 by omega,
          show 64+(64*j+i-(p+64)) = 64*j+i-p by omega, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.false_or]
      · simp [h, show 64*j+i-p < min n 64 by omega]
    · rw [BitVec.getLsbD_of_ge x _ (by omega)]
      split
      · simp [BitVec.getLsbD_extractLsb', show ¬64*j+i-(p+64) < n-64 by omega]
      · simp
  · simp [b, show ¬p+64 ≤ 64*j+i by omega]

def parts (j : Nat) : (ws : List Nat) → Digits (radices ws) → Nat → List Part
  | [], _, _ => []
  | w::ws, d, p => field p j (BitVec.ofNat w d.1.val) ++ parts j ws d.2 (p+w)

theorem parts_bit (p j : Nat) (ws : List Nat) (d : Digits (radices ws))
    (widths : ∀ w ∈ ws, w ≤ 128) (hi : i < 64) :
    (merge (parts j ws d p)).getLsbD i =
      if p ≤ 64*j+i then (bits ws d).getLsbD (64*j+i-p) else false := by
  induction ws generalizing p with
  | nil =>
    simp only [parts, merge, BitVec.getLsbD_zero]
    split
    · exact (BitVec.getLsbD_of_ge _ _ (by simp)).symm
    · rfl
  | cons w ws ih =>
    rw [parts, merge_append, BitVec.getLsbD_or, field_bit _ _ _ (widths _ List.mem_cons_self) hi,
        ih (p+w) d.2 (fun u hu => widths u (List.mem_cons_of_mem _ hu))]
    by_cases inRange : p ≤ 64*j+i
    · rw [if_pos inRange, if_pos inRange]
      have eq : (bits (w::ws) d).getLsbD (64*j+i-p) =
          (bits ws d.2 ++ BitVec.ofNat w d.1.val).getLsbD (64*j+i-p) := by rfl
      rw [eq, BitVec.getLsbD_append]
      by_cases fits : 64*j+i-p < w
      · simp [fits, show ¬p+w ≤ 64*j+i by omega]
      · rw [if_pos (by omega), if_neg fits, BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_or,
          Nat.sub_sub]
    · simp [inRange, show ¬p+w ≤ 64*j+i by omega]

/-- A partial boundary word may contain bits belonging to other fields.
Use the old word for those bits only. -/
def below (p j : Nat) : Word :=
  if p ≤ 64*j then 0#64 else BitVec.allOnes 64 >>> (64 - (p - 64*j))

def keepMask (p len j : Nat) := below p j ||| ~~~below (p+len) j

theorem below_bit (p j : Nat) (hi : i < 64) :
    (below p j).getLsbD i = decide (64*j+i < p) := by
  unfold below
  split
  · simp [show ¬64*j+i < p by omega]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  exact decide_eq_decide.mpr (by omega)

theorem mask_bit (p len j : Nat) (hi : i < 64) :
    (keepMask p len j).getLsbD i = !decide (p ≤ 64*j+i ∧ 64*j+i < p+len) := by
  rw [keepMask, BitVec.getLsbD_or, BitVec.getLsbD_not, below_bit _ _ hi, below_bit _ _ hi]
  apply Bool.eq_iff_iff.mpr
  simp [hi]

/-- Per-word computation, using the old signature as a source for just
the untouched bits. -/
def word (old : Signature) (p : Nat) (ws : List Nat) (d : Digits (radices ws)) (j : Nat) :=
  (unpackWord old j &&& keepMask p ws.sum j) ||| merge (parts j ws d p)

def pack (old : Signature) (p : Nat) (ws : List Nat) (d : Digits (radices ws)) : Signature :=
  packWords 344 (word old p ws d)

variable {ws : List Nat} {p j : Nat}

theorem word_at (old : Signature) (p : Nat) (d : Digits (radices ws)) (hj : j < 344) :
    unpackWord (pack old p ws d) j = word old p ws d j :=
  unpackWord_packWords 344 _ hj

theorem pack_bit (old : Signature) (p : Nat) (d : Digits (radices ws))
    (widths : ∀ w ∈ ws, w ≤ 128) (hi : i < 22016) :
    (pack old p ws d).getLsbD i =
      if p ≤ i ∧ i < p+ws.sum then (bits ws d).getLsbD (i-p) else old.getLsbD i := by
  have low : i%64 < 64 := Nat.mod_lt _ (by decide)
  have eq := congrArg (fun x : Word => x.getLsbD (i%64))
    (word_at old p d (show i/64 < 344 by omega))
  simp only [word, unpackWord, BitVec.getLsbD_extractLsb', low, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, mask_bit _ _ _ low, parts_bit _ _ _ d widths low,
    Nat.div_add_mod] at eq
  rw [eq]
  by_cases bound : p ≤ i ∧ i < p+ws.sum
  · simp [bound]
  · by_cases le : p ≤ i
    · simp [le, show ¬i < p+ws.sum by omega, BitVec.getLsbD_of_ge (bits ws d) (i-p) (by omega)]
    · simp [le]

theorem strip (old : Signature) (d : Digits (radices ws))
    (widths : ∀ w ∈ ws, w ≤ 128) (fits : p + ws.sum ≤ 22016) :
    (pack old p ws d).extractLsb' p ws.sum = bits ws d := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', pack_bit old p d widths (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]
  simp [hk]

/-- Recover the original tuple, including zero-width digits. -/
theorem unpack (old : Signature) (d : Digits (radices ws))
    (widths : ∀ w ∈ ws, w ≤ 128) (fits : p + ws.sum ≤ 22016) :
    PathMemory.digits ws ((pack old p ws d).extractLsb' p ws.sum) = d := by
  rw [strip old d widths fits]
  refine Eq.trans ?_ (Alias29.U2754.Images.Format.inverse _ d)
  exact congrArg (Alias29.U2754.Images.Format.split (radices ws)) (Fin.ext (bits_nat ws d))

private theorem limb_bound (p : Nat) (x : BitVec n) :
    ∑ j ∈ Finset.range 344, (limb p j x).length ≤ 2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range 344,
        ((if p/64 = j then 1 else 0) + (if p/64+1 = j then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold limb
      split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> decide

/-- Across all 344 output words, each field contributes at most four
shifted limbs, even when the field straddles three words. -/
theorem parts_bound (p : Nat) (ws : List Nat) (d : Digits (radices ws)) :
    ∑ j ∈ Finset.range 344, (parts j ws d p).length ≤ 4 * ws.length := by
  induction ws generalizing p with
  | nil => simp [parts]
  | cons w ws ih =>
    simp only [parts, field, List.length_append, Finset.sum_add_distrib, List.length_cons]
    have lo := limb_bound p ((BitVec.ofNat w d.1.val).extractLsb' 0 (min w 64))
    have hi := limb_bound (p+64) ((BitVec.ofNat w d.1.val).extractLsb' 64 (w-64))
    have rest := ih (p+w) d.2
    omega

#print axioms bits_nat
#print axioms field_bit
#print axioms parts_bit
#print axioms mask_bit
#print axioms word_at
#print axioms pack_bit
#print axioms strip
#print axioms unpack
#print axioms parts_bound
end Alias29.U2752.Pack.Fields
