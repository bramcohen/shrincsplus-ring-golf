import Uniform2754LatePrefixBits
import Uniform2754LatePrefixQuote
import Uniform2754LatePrefixRanks
import Mathlib.Algebra.BigOperators.Fin

/-! The executable mask score counts assignments to the marked lanes.
The alphabet is a list with multiplicity. All sums over words are sums
over indices, even when distinct indices encode the same four digits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset _root_.Alias29.Alphabet
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Index (b : ℕ) := Fin (wordCount b)

def entry (b : ℕ) (i : Index b) := word (alphabet b) i.val

def wins (b : ℕ) (z y : Index b) (t : Fin 4) :=
  digit (entry b z) t.val ≤ digit (entry b y) t.val

def marksOf (l : List ℕ) (i : Fin l.length) := dates (l.get i)

theorem sum_choices (b : ℕ) (f : ℕ → ℕ) :
    ((choices b).map f).sum = ∑ z : Index b, f (entry b z) := by
  rw [choices, List.map_map, ←List.sum_toFinset _ List.nodup_range]
  symm
  apply sum_bij (fun z _ => z.val)
  · exact fun z _ => List.mem_toFinset.mpr (List.mem_range.mpr z.isLt)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    exact ⟨⟨i,List.mem_range.mp (List.mem_toFinset.mp hi)⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem count_choices (b : ℕ) (p : ℕ → Bool) :
    ((choices b).filter p).length =
    (univ.filter (fun i : Index b => p (entry b i))).card := by
  have h (l : List ℕ) : (l.filter p).length = (l.map fun v => if p v then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : p a <;> simp [e,ih,Nat.add_comm]
  rw [h, sum_choices, sum_boole, Nat.cast_id]

theorem below_eq (b : ℕ) (z : Index b) (m : ℕ) :
    below b (entry b z) m = (RankMask.below (wins b) z (dates m)).card := by
  unfold below RankMask.below
  split
  · rename_i e
    simp [e,dates_zero,Index]
  rw [count_choices]
  apply congrArg Finset.card
  ext y
  simp only [mem_filter, mem_univ, true_and, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, mem_dates, wins, not_le]
  constructor
  · intro h i hi
    exact (h i.val i.isLt).resolve_left (by simp [hi])
  · intro h i hi
    cases e : m.testBit i with
    | false => exact .inl rfl
    | true => exact .inr (h ⟨i,hi⟩ e)

theorem rankCount_eq (b fail : ℕ) (l : List ℕ) :
    rankCount b fail l =
      ∑ z : Index b, RankMask.score (wins b) (marksOf l)
        (dates (l.foldl (· ||| ·) 0) \ dates fail) (dates fail) z := by
  unfold RankMask.score
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [←sum_subsets]
  unfold rankCount
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [count_bits, sum_choices, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [←Fin.prod_univ_fun_getElem, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [below_eq, dates_and, dates_or]
  rfl

#print axioms rankCount_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
