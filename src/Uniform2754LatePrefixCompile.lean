import Uniform2754LatePrefixRankBound

/-! If eligible lanes are represented by a compact list, the date
constraints can be read from the union of its masks. A forbidden date
with no eligible lanes always fails, hence needs no test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem union_dates (l : List ℕ) (z : ℕ) (s : Fin 4) :
    s ∈ dates (l.foldl (· ||| ·) z) ↔ s ∈ dates z ∨ ∃ m ∈ l, s ∈ dates m := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,dates_or,mem_union]
    simp only [List.mem_cons]
    grind

theorem marked_dates (l : List ℕ) (s : Fin 4) :
    s ∈ dates (l.foldl (· ||| ·) 0) ↔ ∃ i, s ∈ marksOf l i := by
  rw [union_dates,dates_zero]
  simp only [notMem_empty,false_or,marksOf]
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,List.get_mem _ _,h⟩

theorem compact_test (t : ℕ) (last : Bool) (l : List ℕ) (R E : Finset (Fin 4))
    (req : ∀ s, (∃ i, s ∈ marksOf l i) →
      s ∉ dates (if last then 2^(t%4) else 0) → s ∈ R)
    (ban : ∀ s, (∃ i, s ∈ marksOf l i) →
      s ∈ dates (if last then 2^(t%4) else 0) → s ∈ E) :
    price (digitTest (t/4)) (marksOf l) R E ≤ (rankPrice t last l : ℚ) / unit := by
  refine le_trans ?_ (compact_price t last l)
  rw [price_eq,price_eq]
  apply avgMono
  intro z
  unfold probability
  apply avgMono
  intro y
  unfold Masks.ind
  split
  · rename_i ok
    apply le_of_eq
    symm
    apply if_pos
    constructor
    · intro s h
      obtain ⟨mem,off⟩ := mem_sdiff.mp h
      exact ok.1 s (req s ((marked_dates l s).mp mem) off)
    · intro s h hit
      obtain ⟨i,mem,test⟩ := hit
      exact ok.2 s (ban s ⟨i,mem⟩ h) ⟨i,mem,test⟩
  · split_ifs <;> norm_num

#print axioms compact_test
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
