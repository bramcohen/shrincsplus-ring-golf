import Uniform2754ChainLateProofDpBankSizes
import Uniform2754ChainLateProofDpAlphabet

/-! Generate the four rank banks from the packed ticket words. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset CensusDp Alive.RankMask
open _root_.Alias29.Alphabet (word digit)

def alphabetKey (b z : ℕ) := word (Paths.lookup b) z

def maskBelow (z m w : ℕ) : Bool :=
  (List.range 4).all fun t => !m.testBit t || decide (digit w t < digit z t)

def columnFraction (words : List ℕ) (z m : ℕ) : ℚ :=
  (words.countP (maskBelow z m) : ℚ) / words.length

def wordBank (b : ℕ) : Bank :=
  let words := (List.range (Paths.radix b)).map (alphabetKey b)
  Bank.ofKeys (Paths.radix b) (alphabetKey b) (columnFraction words)

theorem maskBelow_iff (b : ℕ) (z y : Fin (Paths.radix b)) (m : ℕ) :
    maskBelow (alphabetKey b z.val) m (alphabetKey b y.val) = true ↔
      ∀ t ∈ unpack m, ¬digitTest b z y t := by
  simp only [maskBelow,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',
    mem_unpack,digitTest,Paths.digitAt,alphabetKey,not_le]
  constructor
  · intro h t ht
    rw [Nat.mod_eq_of_lt t.isLt]
    exact of_decide_eq_true ((h t.val t.isLt).resolve_left (by simp [ht]))
  · intro h t ht
    cases bit : m.testBit t with
    | false => exact .inl rfl
    | true =>
      have a := h ⟨t,ht⟩ bit
      exact .inr (decide_eq_true (by simpa only [Nat.mod_eq_of_lt ht] using a))

theorem columnFraction_eq (b z : ℕ) (hz : z < Paths.radix b) (m : ℕ) :
    columnFraction ((List.range (Paths.radix b)).map (alphabetKey b)) (alphabetKey b z) m =
      fractionAt b z (unpack m) := by
  have mem (y : Fin (Paths.radix b)) :
      y ∈ below (digitTest b) ⟨z,hz⟩ (unpack m) ↔
        ∀ t ∈ unpack m, ¬digitTest b ⟨z,hz⟩ y t := by
    simp only [below,mem_filter,mem_univ,true_and]
  rw [fractionAt,dif_pos hz,columnFraction,List.length_map,List.length_range,
    List.countP_map,count_range]
  congr 2
  symm
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr y.isLt,
      (maskBelow_iff b ⟨z,hz⟩ y m).mpr ((mem y).mp hy)⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    obtain ⟨r,a⟩ := mem_filter.mp hi
    let y : Fin (Paths.radix b) := ⟨i,mem_range.mp r⟩
    exact ⟨y,(mem y).mpr ((maskBelow_iff b ⟨z,hz⟩ y m).mp a),rfl⟩

theorem wordBank_counts (b : ℕ) :
    (wordBank b).Counts (Paths.radix b) (fun z m => fractionAt b z (unpack m))
      (Bank.keyIndex (Paths.radix b) (alphabetKey b)) :=
  Bank.counts_ofKeys _ _ _ _ (fun z h m _ => columnFraction_eq b z h m)

theorem wordBank_rows (b : ℕ) :
    (wordBank b).rows.length =
      if b = 0 then 134 else if b = 1 then 180 else if b < 8 then 375 else 315 := by
  simp only [wordBank,Bank.ofKeys,List.length_map]
  change distinctRankWords (Paths.lookup b) (Paths.radix b) = _
  by_cases top : b = 0
  · subst b; exact top_rank_words
  by_cases second : b = 1
  · subst b; exact second_rank_words
  rw [Paths.lookup,Paths.radix,if_neg top,if_neg second,if_neg (by omega : ¬b < 2),
    if_neg top,if_neg second]
  by_cases middle : b < 8
  · simp only [if_pos middle]; exact middle_rank_words
  · simp only [if_neg middle]; exact last_rank_words

#print axioms wordBank_rows
#print axioms wordBank_counts
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
