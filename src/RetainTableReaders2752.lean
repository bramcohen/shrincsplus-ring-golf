import RetainDemand2752
import RetainLastDirect2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open WideFinal
open PhysicalSum.ChainRim.Duty.LatePair.Joint (checkedRank checkedRank_eq)
open PhysicalSum.ChainRim.PackedRow.MenuDP (finalRows)
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift (finalRows4)
open RetainDemand2752 (Hint)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure ReaderHints where
  front : Fin 4 → ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Hint
  rear : ℕ → ℕ → Bool → ℕ → Hint
  four : ℕ → ℕ → Bool → ℕ → Fin 4 → WarmAction2752.Plan

def packedDegree (q n : ℕ) (big : Bool) := max (if big then q else min q 12) n

theorem packedDegree_le {q n : ℕ} (big : Bool) (hq : q ≤ 28) (hn : n ≤ 31) :
    packedDegree q n big ≤ 31 := by unfold packedDegree; split <;> omega

def packedTables (q : ℕ) (H : ReaderHints) : RetainPacked2752.Tables where
  front := fun d m r b big n i =>
    let D := packedDegree q n big
    if q ≤ 28 ∧ n ≤ 31 ∧ i ≤ n then
      RetainDemand2752.frontRead (H.front d m r b big D) D r q (Ordinary2754.cap q) b m big d n i
    else (tables q).front d m r b big n i
  rear := fun r l m big s n i =>
    let D := packedDegree q n big
    if q ≤ 28 ∧ n ≤ 31 ∧ i ≤ n ∧ s ≤ n ∧ m < 16 ∧ l ≤ q then
      if r = 0 then RetainDemand2752.rearRead (H.rear l m big D) D q (Ordinary2754.cap q) l m big n s i
      else RetainDemand2752.fourRead (H.four l m big D) D q (Ordinary2754.cap q) l m big n s i
    else (tables q).rear r l m big s n i
  rank := fun s p y j v => checkedRank (2^500) s (LightMaskList.maskOf v) p y j

theorem packedTables_eq (q : ℕ) (H : ReaderHints) : packedTables q H = tables q := by
  have a : (packedTables q H).front = (tables q).front := by
    funext d m r b big n i
    simp only [packedTables]
    split
    next ok =>
      obtain ⟨hq,hn,hi⟩ := ok
      exact (packedFront _ _ _ _ _ _ _ _ _ _ hq (packedDegree_le big hq hn) (le_max_right _ _) hi).symm
    next => rfl
  have b : (packedTables q H).rear = (tables q).rear := by
    funext r l m big s n i
    simp only [packedTables]
    split
    next ok =>
      obtain ⟨hq,hn,hi,hs,hm,hl⟩ := ok
      have hd := packedDegree_le big hq hn
      simp only [tables]
      split
      · exact (packedTwo _ _ _ _ _ _ _ _ _ hq hd hm hl (le_max_right _ _) hs hi).symm
      · exact (packedFour _ _ _ _ _ _ _ _ _ hq hd hl (le_max_right _ _) hs hi).symm
    next => rfl
  have c : (packedTables q H).rank = (tables q).rank := by
    simp only [packedTables, tables, checkedRank_eq]
  change RetainPacked2752.Tables.mk (packedTables q H).front (packedTables q H).rear (packedTables q H).rank = _
  rw [a,b,c]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
