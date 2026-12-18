import Uniform2754ChainLateProofPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def window (v : Population k n j x) (start stop : ℕ) :=
  v.R.filter fun i => start < v.r i ∧ v.r i ≤ stop

def oddGap (v : Population k n j x) (start stop : ℕ) :=
  (window v start stop).filter fun i => (v.d i).natAbs ≠ 1

theorem dateWindow (v : Population k n j x) (b c : ℕ) (date : j = b+c) (hc : c<4) :
    active v ⊆ (v.C ∪ window v b (j+1)) ∪ window v (b-4) b ∪ window v (b-8) (b-4) ∪
      (if c < 2 then window v (b-12) (b-8) else ∅) := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hi)))
  obtain ⟨hr,age⟩ := mem_filter.mp hi
  obtain ⟨lo,up,_⟩ := v.valid i hr
  split <;> simp only [mem_union,window,mem_filter,hr,true_and,notMem_empty,or_false] <;> omega

theorem tagWindow (v : Population k n j x) (b c : ℕ) (date : j = b+c) (age : ℕ)
    (ha : age = 9 ∨ age = 10) :
    flagged v age ⊆ oddGap v b (j+1) ∪ oddGap v (b-4) b ∪ oddGap v (b-8) (b-4) ∪
      (if c = 0 ∧ age = 10 then oddGap v (b-12) (b-8) else ∅) := by
  intro i hi
  obtain ⟨hr,ne,lt⟩ := mem_filter.mp hi
  obtain ⟨lo,up,_⟩ := v.valid i hr
  split <;> simp only [mem_union,oddGap,window,mem_filter,hr,ne,true_and,and_true,notMem_empty,or_false] <;> omega

theorem threePlus {s a b c d : Finset (Fin n)} {w x y z : ℕ}
    (sub : s ⊆ a ∪ b ∪ c ∪ d) (hw : a.card ≤ w) (hx : b.card ≤ x)
    (hy : c.card ≤ y) (hz : d.card ≤ z) : s.card ≤ w+x+y+z := by
  have h := card_le_card sub
  have := card_union_le (a ∪ b ∪ c) d
  have e := card_union_le (a ∪ b) c
  have f := card_union_le a b
  omega

theorem fromWindows (v : Population k n j x) (b c : ℕ) (date : j = b+c) (hc : c < 4)
    (w X Y Z tx ty tz : ℕ)
    (hw : (v.C ∪ window v b (j+1)).card ≤ w)
    (hx : (window v (b-4) b).card ≤ X)
    (hy : (window v (b-8) (b-4)).card ≤ Y)
    (hz : (window v (b-12) (b-8)).card ≤ Z)
    (cur : (oddGap v b (j+1)).card ≤ 1)
    (px : (oddGap v (b-4) b).card ≤ tx)
    (py : (oddGap v (b-8) (b-4)).card ≤ ty)
    (pz : (oddGap v (b-12) (b-8)).card ≤ tz) :
    (packed n (w+X+Y+if c<2 then Z else 0)
      ((if w>0 then 1 else 0)+tx+ty) (if c=0 then tz else 0)).covers v := by
  have now : (oddGap v b (j+1)).card ≤ (if w>0 then 1 else 0) := by
    split
    · exact cur
    · have sub : oddGap v b (j+1) ⊆ v.C ∪ window v b (j+1) :=
        (filter_subset _ _).trans subset_union_right
      have := card_le_card sub
      omega
  apply packedFromDates
  · refine threePlus (dateWindow v b c date hc) hw hx hy ?_
    split <;> simp_all only [card_empty,le_refl]
  · simpa using threePlus (tagWindow v b c date 9 (.inl rfl)) now px py
      (z:=0) (by simp)
  · refine threePlus (tagWindow v b c date 10 (.inr rfl)) now px py ?_
    by_cases e : c=0 <;> simp [e,pz]
#print axioms fromWindows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
