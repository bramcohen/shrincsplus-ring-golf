import Uniform2753ScreenCensus

/-! Count the branches of the digit decoder by partitioning bounded words
first by their leading digit, then by their left-half sum. All widths are
local, including the cut digit of HT3. -/

namespace Uniform2752.Rank
open Uniform2753.CountScreen Finset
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

#print axioms ways_eq
#print axioms by_digit
#print axioms mem_append
#print axioms by_sum
end Uniform2752.Rank
