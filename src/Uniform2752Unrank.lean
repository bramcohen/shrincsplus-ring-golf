import Uniform2752RankCount

/-! A two-half decoder in the order of Alias29JointWord.unrankWots.
First select the left sum. The left rank is the quotient by the number
of right words, the right rank the remainder. Within a half, try digits
in increasing order. The inverse recovers the rank even at the two ends
of a nonempty block and when adjacent blocks are empty. -/

namespace Uniform2752.Rank
open Uniform2753.CountScreen Finset
variable {n m : ℕ}

/-- Look up a rank in consecutive blocks. -/
def seek (c : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, r => (0,r)
  | k+1, r =>
    if r < c 0 then (0,r)
    else let p := seek (fun i => c (i+1)) k (r - c 0)
         (p.1+1,p.2)

theorem seek_spec (c : ℕ → ℕ) (k r : ℕ) (hr : r < ∑ i ∈ range k, c i) :
    let p := seek c k r
    p.1 < k ∧ p.2 < c p.1 ∧ (∑ i ∈ range p.1, c i) + p.2 = r := by
  induction k generalizing c r with
  | zero => simp at hr
  | succ k ih =>
    rw [sum_range_succ'] at hr
    by_cases lt : r < c 0
    · simp [seek, lt]
    obtain ⟨a, b, e⟩ := ih (fun i => c (i+1)) (r - c 0) (by omega)
    simp only [seek, if_neg lt, Nat.succ_lt_succ_iff, sum_range_succ']
    exact ⟨a, b, by omega⟩

def half : {n : ℕ} → Digits n → ℕ → ℕ → Digits n
  | 0, _, _, _ => Fin.elim0
  | _+1, w, s, r =>
    let p := seek (digitBlock w s) (w 0) r
    Fin.cons p.1 (half (Fin.tail w) (s-p.1) p.2)

def rankHalf : {n : ℕ} → Digits n → ℕ → Digits n → ℕ
  | 0, _, _, _ => 0
  | _+1, w, s, v =>
    (∑ d ∈ range (v 0), digitBlock w s d) + rankHalf (Fin.tail w) (s-v 0) (Fin.tail v)

theorem half_spec (w : Digits n) (s r : ℕ) (hr : r < (words w s).card) :
    half w s r ∈ words w s ∧ rankHalf w s (half w s r) = r := by
  induction n generalizing s r with
  | zero =>
    have small : (words w s).card ≤ 1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (words w s).card by omega)
    exact ⟨Subsingleton.elim v (half w s r) ▸ hv, by rw [rankHalf]; omega⟩
  | succ n ih =>
    rw [by_digit] at hr
    let p := seek (digitBlock w s) (w 0) r
    obtain ⟨lt, sub, eq⟩ := seek_spec (digitBlock w s) (w 0) r hr
    change p.2 < digitBlock w s p.1 at sub
    have ds : p.1 ≤ s := by
      by_contra bad
      simp [digitBlock, bad] at sub
    rw [digitBlock, if_pos ds, ways_eq] at sub
    obtain ⟨mem, back⟩ := ih (Fin.tail w) (s-p.1) p.2 sub
    obtain ⟨bound, total⟩ := mem_words.mp mem
    let t := half (Fin.tail w) (s-p.1) p.2
    change Fin.cons p.1 t ∈ words w s ∧ rankHalf w s (Fin.cons p.1 t) = r
    constructor
    · refine mem_words.mpr ⟨?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact lt
        | succ i => rw [Fin.cons_succ]; exact bound i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, t, total]
        omega
    · have tail : Fin.tail (Fin.cons p.1 t : Digits (n+1)) = t := by funext i; simp [Fin.tail]
      rw [rankHalf, Fin.cons_zero, tail, back]
      exact eq

def split (w : Digits (m+n)) (s r : ℕ) : Digits (m+n) :=
  let p := seek (splitBlock w s) (s+1) r
  let count := ways (right w) (s-p.1)
  Fin.append (half (left w) p.1 (p.2 / count)) (half (right w) (s-p.1) (p.2 % count))

def rankSplit (w : Digits (m+n)) (s : ℕ) (v : Digits (m+n)) : ℕ :=
  let t := ∑ i, left v i
  (∑ j ∈ range t, splitBlock w s j) +
    (ways (right w) (s-t) * rankHalf (left w) t (left v) + rankHalf (right w) (s-t) (right v))

theorem split_spec (w : Digits (m+n)) (s r : ℕ) (hr : r < (words w s).card) :
    split w s r ∈ words w s ∧ rankSplit w s (split w s r) = r := by
  rw [by_sum] at hr
  let p := seek (splitBlock w s) (s+1) r
  obtain ⟨lt, sub, eq⟩ := seek_spec (splitBlock w s) (s+1) r hr
  let count := ways (right w) (s-p.1)
  change p.2 < ways (left w) p.1 * count at sub
  have pos : 0 < count := Nat.pos_of_ne_zero (by intro h; simp [h] at sub)
  have a := (Nat.div_lt_iff_lt_mul pos).mpr sub
  rw [ways_eq] at a
  have b : p.2 % count < (words (right w) (s-p.1)).card := by
    rw [← ways_eq]
    exact Nat.mod_lt _ pos
  obtain ⟨hu, bu⟩ := half_spec _ _ _ a
  obtain ⟨hv, bv⟩ := half_spec _ _ _ b
  refine ⟨mem_append (Nat.le_of_lt_succ lt) hu hv, ?_⟩
  let u := half (left w) p.1 (p.2 / count)
  let v := half (right w) (s-p.1) (p.2 % count)
  have le : left (Fin.append u v) = u := by funext i; simp [left]
  have ri : right (Fin.append u v) = v := by funext i; simp [right]
  have su : (∑ i, u i) = p.1 := (mem_words.mp hu).2
  change rankSplit w s (Fin.append u v) = r
  simp only [rankSplit, le, ri, su]
  rw [show rankHalf (left w) p.1 u = _ from bu,
      show rankHalf (right w) (s-p.1) v = _ from bv, Nat.div_add_mod]
  exact eq

def decoderAt {k : ℕ} (h : m+n = k) (w : Digits k) (s r : ℕ) : Digits k := by
  subst k
  exact split w s r

def encoderAt {k : ℕ} (h : m+n = k) (w : Digits k) (s : ℕ) (v : Digits k) : ℕ := by
  subst k
  exact rankSplit w s v

theorem decoderAt_spec {k : ℕ} (h : m+n = k) (w : Digits k) (s r : ℕ)
    (hr : r < (words w s).card) :
    decoderAt h w s r ∈ words w s ∧ encoderAt h w s (decoderAt h w s r) = r := by
  subst k
  exact split_spec w s r hr

/-- As in htLeft and htRight, assign the odd digit to the left half. -/
def decode (w : Digits n) (s : ℕ) :=
  decoderAt (m := (n+1)/2) (n := n/2) (by omega) w s

def encode (w : Digits n) (s : ℕ) :=
  encoderAt (m := (n+1)/2) (n := n/2) (by omega) w s

theorem decode_spec (w : Digits n) (s r : ℕ) (hr : r < (words w s).card) :
    decode w s r ∈ words w s ∧ encode w s (decode w s r) = r :=
  decoderAt_spec (m := (n+1)/2) (n := n/2) (by omega) w s r hr

theorem decode_bij (w : Digits n) (s : ℕ) :
    Set.BijOn (decode w s) ↑(range (words w s).card) ↑(words w s) := by
  have maps : Set.MapsTo (decode w s) ↑(range (words w s).card) ↑(words w s) :=
    fun r hr => (decode_spec w s r (mem_range.mp hr)).1
  have inj : Set.InjOn (decode w s) ↑(range (words w s).card) := by
    intro r hr t ht eq
    exact (decode_spec w s r (mem_range.mp hr)).2.symm.trans
      ((congrArg (encode w s) eq).trans (decode_spec w s t (mem_range.mp ht)).2)
  exact ⟨maps, inj, surjOn_of_injOn_of_card_le _ maps inj (by rw [card_range])⟩

theorem encode_spec (w : Digits n) (s : ℕ) (v : Digits n) (hv : v ∈ words w s) :
    encode w s v < (words w s).card ∧ decode w s (encode w s v) = v := by
  obtain ⟨r, hr, rfl⟩ := (decode_bij w s).surjOn hv
  have lt := mem_range.mp hr
  rw [(decode_spec w s r lt).2]
  exact ⟨lt, rfl⟩

#print axioms seek_spec
#print axioms half_spec
#print axioms split_spec
#print axioms decoderAt_spec
#print axioms decode_spec
#print axioms decode_bij
#print axioms encode_spec
end Uniform2752.Rank
