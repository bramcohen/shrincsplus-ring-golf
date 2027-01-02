import Uniform2753ScreenCensus

namespace Uniform2752.Rank
open Uniform2753.CountScreen Finset

section
variable {n m : ℕ}

def words (w : Digits n) (s : ℕ) := (box w).filter fun d => (∑ i, d i) = s

theorem mem_words {w d : Digits n} {s : ℕ} :
    d ∈ words w s ↔ (∀ i, d i < w i) ∧ (∑ i, d i) = s := by
  simp only [words, mem_filter, mem_box]

/-- Extract coefficients when the whole box fits in a radix cell.
The fallback keeps the decoder exact for arbitrary widths. -/
def ways (w : Digits n) (s : ℕ) :=
  if (∏ i, w i) < radix then coeff (packed 0 w w) s else (words w s).card

theorem ways_eq (w : Digits n) (s : ℕ) : ways w s = (words w s).card := by
  unfold ways
  split
  · rename_i fit
    have h : (box w).card < radix := by
      simpa only [box, Fintype.card_piFinset, card_range] using fit
    rw [packed_eq _ _ _ (fun _ => le_rfl), coeff_sum _ _ _ h]
    simp only [degree, zero_mul, add_zero, words]
  · rfl

def digitBlock (w : Digits (n+1)) (s d : ℕ) :=
  if d ≤ s then ways (Fin.tail w) (s-d) else 0

theorem by_digit (w : Digits (n+1)) (s : ℕ) :
    (words w s).card = ∑ d ∈ range (w 0), digitBlock w s d := by
  have maps : Set.MapsTo (fun v : Digits (n+1) => v 0) ↑(words w s) ↑(range (w 0)) :=
    fun _ h => mem_range.mpr ((mem_words.mp h).1 0)
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro d hd
  by_cases ds : d ≤ s
  · rw [digitBlock, if_pos ds, ways_eq]
    refine card_bij' (fun v _ => Fin.tail v) (fun t _ => Fin.cons d t) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hm, e⟩ := mem_filter.mp hv
      obtain ⟨lt, sum⟩ := mem_words.mp hm
      rw [Fin.sum_univ_succ] at sum
      exact mem_words.mpr ⟨fun i => lt i.succ, by simp only [Fin.tail]; omega⟩
    · intro t ht
      obtain ⟨lt, sum⟩ := mem_words.mp ht
      refine mem_filter.mpr ⟨mem_words.mpr ⟨?_, ?_⟩, Fin.cons_zero ..⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using mem_range.mp hd
        | succ i => simpa [Fin.tail] using lt i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, sum]
        omega
    · intro v hv
      have h : v 0 = d := (mem_filter.mp hv).2
      rw [← h, Fin.cons_self_tail]
    · intro t _
      funext i
      simp [Fin.tail]
  · rw [digitBlock, if_neg ds, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hm, e⟩ := mem_filter.mp hv
    have total := (mem_words.mp hm).2
    rw [Fin.sum_univ_succ] at total
    omega

def left (v : Digits (m+n)) : Digits m := fun i => v (Fin.castAdd n i)
def right (v : Digits (m+n)) : Digits n := fun i => v (Fin.natAdd m i)

theorem join (v : Digits (m+n)) : Fin.append (left v) (right v) = v := by
  funext i
  cases i using Fin.addCases <;> simp [left, right]

theorem mem_append {u : Digits m} {v : Digits n} {w : Digits (m+n)} {s t : ℕ}
    (ht : t ≤ s) (hu : u ∈ words (left w) t) (hv : v ∈ words (right w) (s-t)) :
    Fin.append u v ∈ words w s := by
  obtain ⟨lu, su⟩ := mem_words.mp hu
  obtain ⟨lv, sv⟩ := mem_words.mp hv
  apply mem_words.mpr
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact lu i
    | right i => rw [Fin.append_right]; exact lv i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, su, sv]
    omega

def splitBlock (w : Digits (m+n)) (s t : ℕ) :=
  ways (left w) t * ways (right w) (s-t)

theorem by_sum (w : Digits (m+n)) (s : ℕ) :
    (words w s).card = ∑ t ∈ range (s+1), splitBlock w s t := by
  let tag (v : Digits (m+n)) := ∑ i, left v i
  have maps : Set.MapsTo tag ↑(words w s) ↑(range (s+1)) := by
    intro v hv
    have total := (mem_words.mp hv).2
    rw [Fin.sum_univ_add] at total
    exact mem_range.mpr (Nat.lt_succ_of_le (total ▸ Nat.le_add_right _ _))
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro t ht
  rw [splitBlock, ways_eq, ways_eq, ← card_product]
  refine card_bij' (fun v _ => (left v, right v)) (fun p _ => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hm, e⟩ := mem_filter.mp hv
    obtain ⟨lt, sum⟩ := mem_words.mp hm
    rw [Fin.sum_univ_add] at sum
    refine mem_product.mpr ⟨mem_words.mpr ⟨fun _ => lt _, e⟩, mem_words.mpr ⟨fun _ => lt _, ?_⟩⟩
    unfold tag left at e
    simp only [right]
    omega
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_append (Nat.le_of_lt_succ (mem_range.mp ht)) a b, ?_⟩
    simpa only [tag, left, Fin.append_left] using (mem_words.mp a).2
  · intro v _
    exact join v
  · intro p _
    apply Prod.ext <;> funext i <;> simp [left, right]
end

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

end Uniform2752.Rank
