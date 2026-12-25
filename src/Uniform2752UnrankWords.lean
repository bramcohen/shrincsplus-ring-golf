import Uniform2752Unrank

/-! Bounded word arithmetic for the HT digit decoder. The split scans
the first V buckets and defaults to the last one as in splitFind. The
digit scan uses the width of its own position. Counts are built in
64-bit suffix tables by adding the branches for successive digits. -/

namespace Uniform2752.Rank.WordScan
open Uniform2753.CountScreen Finset
set_option autoImplicit false

abbrev W := BitVec 64
abbrev Wide := BitVec 128
abbrev Values (n : ℕ) := Fin n → W
def unpack {n : ℕ} (v : Values n) : Digits n := fun i => (v i).toNat

/-- The cursor and residual are unsigned. A zero-size bucket always
advances the cursor, even for rank zero. -/
def scan {b : ℕ} (bucket : W → BitVec b) : ℕ → W → BitVec b → W × BitVec b
  | 0, i, r => (i,r)
  | k+1, i, r =>
    let c := bucket i
    if r < c then (i,r) else scan bucket k (i+1) (r-c)

theorem scan_eq {b : ℕ} (bucket : W → BitVec b) (c : ℕ → ℕ)
    (k : ℕ) (i : W) (r : BitVec b) (room : i.toNat + k < 2^64)
    (correct : ∀ j < k, (bucket (BitVec.ofNat 64 (i.toNat + j))).toNat = c j) :
    let z := scan bucket k i r
    let p := seek c k r.toNat
    z.1.toNat = i.toNat + p.1 ∧ z.2.toNat = p.2 := by
  induction k generalizing c i r with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have head : (bucket i).toNat = c 0 := by simpa using correct 0 (by omega)
    by_cases lt : r < bucket i
    · have h : r.toNat < c 0 := head ▸ BitVec.lt_def.mp lt
      simp [scan, seek, lt, h]
    have h : ¬ r.toNat < c 0 := by rw [← head, ← BitVec.lt_def]; exact lt
    have next : (i+1).toNat = i.toNat+1 := by
      rw [BitVec.toNat_add, show (1:W).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    have sub : (r - bucket i).toNat = r.toNat - c 0 := by
      rw [BitVec.toNat_sub_of_le (by rwa [BitVec.le_def, head, ← not_lt]), head]
    have tail := ih (fun j => c (j+1)) (i+1) (r-bucket i) (by rw [next]; omega)
      (fun j hj => by rw [next, show i.toNat + 1 + j = i.toNat + (j+1) by omega]
                      exact correct _ (by omega))
    simp only [scan, if_neg lt, seek, if_neg h]
    rw [next, sub] at tail
    exact ⟨tail.1.trans (by omega), tail.2⟩

/-- When the rank is valid the last bucket requires no comparison. -/
theorem last_bucket (c : ℕ → ℕ) (k r : ℕ) (hr : r < ∑ i ∈ range (k+1), c i) :
    seek c k r = seek c (k+1) r := by
  induction k generalizing c r with
  | zero =>
    have lt : r < c 0 := by simpa using hr
    simp [seek, lt]
  | succ k ih =>
    rw [sum_range_succ'] at hr
    by_cases lt : r < c 0
    · simp [seek, lt]
    have rest := ih (fun j => c (j+1)) (r-c 0) (by omega)
    conv_lhs => rw [seek]
    conv_rhs => rw [seek]
    simp only [if_neg lt, rest]

variable {m n : ℕ}

/-- A whole half has at most 54^11 possibilities before fixing a sum. -/
structure Fits (w : Digits n) : Prop where
  length : n ≤ 11
  width : ∀ i, w i ≤ 54

theorem Fits.tail {w : Digits (n+1)} (h : Fits w) : Fits (Fin.tail w) :=
  ⟨(Nat.le_succ _).trans h.length, fun i => h.width i.succ⟩

/-- Fixing the sum leaves at most ten free digits. In particular the
double of any partial remainder below the divisor still fits one word. -/
theorem Fits.count58 {w : Digits n} (h : Fits w) (s : ℕ) : (words w s).card < 2^58 := by
  cases n with
  | zero =>
    exact (card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)).trans_lt (by decide)
  | succ n =>
    have inj : (words w s).card ≤ (box (Fin.tail w)).card := by
      apply card_le_card_of_injOn (fun v => Fin.tail v)
      · intro v hv
        exact mem_box.mpr fun i => (mem_words.mp hv).1 i.succ
      intro u hu v hv same
      have a := (mem_words.mp hu).2
      have b := (mem_words.mp hv).2
      rw [Fin.sum_univ_succ] at a b
      change u 0 + ∑ i, Fin.tail u i = s at a
      change v 0 + ∑ i, Fin.tail v i = s at b
      change Fin.tail u = Fin.tail v at same
      rw [same] at a
      have first : u 0 = v 0 := by omega
      exact (Fin.cons_self_tail u).symm.trans (by rw [first, same, Fin.cons_self_tail])
    calc
      _ ≤ (box (Fin.tail w)).card := inj
      _ = ∏ i, Fin.tail w i := by simp only [box, Fintype.card_piFinset, card_range]
      _ ≤ ∏ _ : Fin n, (54 : ℕ) := prod_le_prod' fun i _ => h.width i.succ
      _ = 54^n := by simp
      _ ≤ 54^10 := Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le_succ h.length)
      _ < _ := by decide

theorem Fits.count {w : Digits n} (h : Fits w) (s : ℕ) : (words w s).card < 2^64 :=
  (h.count58 s).trans (by decide)

/-- All sums from zero to the largest candidate target are stored. -/
abbrev Table := Vector W 436

def lookup (t : Table) (s : W) : W :=
  if h : s.toNat < 436 then t[s.toNat] else 0

def TableOK (t : Table) (w : Digits n) : Prop :=
  ∀ s : W, s.toNat < 436 → (lookup t s).toNat = (words w s.toNat).card

def branch (t : Table) (s d : W) : W := if d ≤ s then lookup t (s-d) else 0

theorem branch_eq {w : Digits (n+1)} {t : Table} (ok : TableOK t (Fin.tail w))
    (s : W) (hs : s.toNat < 436) (d : W) :
    (branch t s d).toNat = digitBlock w s.toNat d.toNat := by
  by_cases le : d ≤ s
  · have sub := BitVec.toNat_sub_of_le le
    rw [branch, if_pos le, ok _ (by rw [sub]; omega), sub, digitBlock,
      if_pos (BitVec.le_def.mp le), ways_eq]
  · rw [branch, if_neg le, digitBlock, if_neg (mt BitVec.le_def.mpr le)]
    rfl

def accumulate (f : W → W) : ℕ → W
  | 0 => 0
  | k+1 => accumulate f k + f (BitVec.ofNat 64 k)

theorem accumulate_eq (f : W → W) (c : ℕ → ℕ) (k : ℕ)
    (exactAt : ∀ d < k, (f (BitVec.ofNat 64 d)).toNat = c d)
    (small : (∑ d ∈ range k, c d) < 2^64) :
    (accumulate f k).toNat = ∑ d ∈ range k, c d := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih =>
    rw [sum_range_succ] at small ⊢
    rw [accumulate, BitVec.toNat_add, ih (fun d hd => exactAt d (by omega)) (by omega),
      exactAt k (by omega), Nat.mod_eq_of_lt small]

def base : Table := Vector.ofFn fun i => if i.val = 0 then 1 else 0

def extend (t : Table) (width : ℕ) : Table :=
  Vector.ofFn fun s => accumulate (branch t (BitVec.ofNat 64 s.val)) width

theorem base_ok (w : Digits 0) : TableOK base w := by
  intro s hs
  rw [lookup, dif_pos hs, base, Vector.getElem_ofFn]
  by_cases z : s.toNat = 0
  · have all : words w s.toNat = {Fin.elim0} := by
      ext d
      simp [mem_words, z, Subsingleton.elim d (Fin.elim0 : Digits 0)]
    rw [all]
    simp [z]
  · have none : words w s.toNat = ∅ := by
      ext d
      simp [mem_words, Ne.symm z]
    simp [none, z]

theorem extend_ok {w : Digits (n+1)} (h : Fits w)
    {t : Table} (ok : TableOK t (Fin.tail w)) : TableOK (extend t (w 0)) w := by
  intro s hs
  rw [lookup, dif_pos hs, extend, Vector.getElem_ofFn, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, by_digit]
  apply accumulate_eq
  · intro d hd
    have small : d < 2^64 := (hd.trans_le (h.width 0)).trans (by decide)
    rw [branch_eq ok _ hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · rw [← by_digit]
    exact h.count _

/-- Build the suffix tables once. At each recursive call the decoder
uses the previously built table for the remaining positions. -/
structure Half (n : ℕ) where
  table : Table
  run : W → W → Values n

def build : {n : ℕ} → Digits n → Half n
  | 0, _ => ⟨base, fun _ _ => Fin.elim0⟩
  | _+1, w =>
    let tail := build (Fin.tail w)
    ⟨extend tail.table (w 0), fun s r =>
      let d := scan (branch tail.table s) (w 0) 0 r
      Fin.cons d.1 (tail.run (s-d.1) d.2)⟩

theorem table_ok {w : Digits n} (h : Fits w) : TableOK (build w).table w := by
  induction n with
  | zero => exact base_ok w
  | succ n ih => exact extend_ok h (ih h.tail)

theorem scan_zero {b : ℕ} (f : W → BitVec b) (c : ℕ → ℕ)
    (k : ℕ) (r : BitVec b) (room : k < 2^64)
    (correct : ∀ d < k, (f (BitVec.ofNat 64 d)).toNat = c d) :
    let z := scan f k 0 r
    let p := seek c k r.toNat
    z.1.toNat = p.1 ∧ z.2.toNat = p.2 := by
  simpa using scan_eq f c k 0 r (by simpa using room) (by simpa using correct)

theorem half_ok {w : Digits n} (h : Fits w) (s r : W) (hs : s.toNat < 436)
    (hr : r.toNat < (words w s.toNat).card) :
    unpack ((build w).run s r) = half w s.toNat r.toNat := by
  induction n generalizing s r with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let t := build (Fin.tail w)
    let z := scan (branch t.table s) (w 0) 0 r
    let p := seek (digitBlock w s.toNat) (w 0) r.toNat
    have room : w 0 < 2^64 := (h.width 0).trans_lt (by decide)
    have eq : z.1.toNat = p.1 ∧ z.2.toNat = p.2 := by
      apply scan_zero _ _ _ _ room
      intro d hd
      rw [branch_eq (w := w) (table_ok h.tail) s hs,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hd.trans room)]
    rw [by_digit] at hr
    have sub : p.2 < digitBlock w s.toNat p.1 :=
      (seek_spec (digitBlock w s.toNat) (w 0) _ hr).2.1
    have ds : p.1 ≤ s.toNat := by
      by_contra bad
      simp [digitBlock, bad] at sub
    rw [digitBlock, if_pos ds, ways_eq] at sub
    have delta : (s-z.1).toNat = s.toNat - p.1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, eq.1]; exact ds), eq.1]
    have rest := ih h.tail (s-z.1) z.2 (by rw [delta]; omega)
      (by rw [delta, eq.2]; exact sub)
    rw [delta, eq.2] at rest
    change unpack (Fin.cons z.1 (t.run (s-z.1) z.2)) =
      Fin.cons p.1 (half (Fin.tail w) (s.toNat - p.1) p.2)
    funext j
    cases j using Fin.cases with
    | zero => simpa only [unpack, Fin.cons_zero] using eq.1
    | succ j => simpa only [unpack, Fin.cons_succ] using congrFun rest j

#print axioms scan_eq
#print axioms last_bucket
#print axioms Fits.count58
#print axioms table_ok
#print axioms half_ok
end Uniform2752.Rank.WordScan
