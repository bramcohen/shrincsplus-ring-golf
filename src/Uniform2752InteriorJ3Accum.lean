import Uniform2752InteriorJ3Absorb

/-! Weighted column accumulators (InteriorLoadBound2752 section 5.1). `AccPacks acc S`:
column `col`, row `jj` of the packed accumulator holds in lane `r` the value
`S r col jj`. `addRow_spec`: adding a sparse series of column weights times the
running maximum adds, per column, the weight sum `cntSum` times the maximum. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

structure AccPacks (W n C : Nat) (R : List Nat) (acc : List (List Nat)) (S : Nat → Nat → Nat → Nat) : Prop where
  len : acc.length = C
  rowlen : ∀ col < C, (acc.getD col []).length = n
  rows : ∀ col < C, ∀ jj < n, (acc.getD col []).getD jj 0 = pk W (R.map fun r => S r col jj)

/-- The weight of column `col` in a series. -/
def cntSum (col : Nat) (ser : List (Nat × Nat)) : Nat :=
  ((ser.filter fun x => decide (x.1 = col)).map (·.2)).sum

def addRow (acc : List (List Nat)) (best : List Nat) (ser : List (Nat × Nat)) : List (List Nat) :=
  ser.foldl (fun a cc => a.modify cc.1 fun row => List.zipWith (fun x b => x + b * cc.2) row best) acc

theorem getD_modify {α : Type} (d : α) (f : α → α) (l : List α) (c col : Nat) (h : col < l.length) :
    (l.modify c f).getD col d = if c = col then f (l.getD col d) else l.getD col d := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_modify, List.getD_eq_getElem _ _ h]

theorem accPacks_modify (W V n C : Nat) (R : List Nat) (acc : List (List Nat)) (S : Nat → Nat → Nat → Nat)
    (best : List Nat) (B : Nat → List Nat) (c cnt : Nat)
    (hA : AccPacks W n C R acc S) (hB : Packs W V n R best B) :
    AccPacks W n C R (acc.modify c fun row => List.zipWith (fun x b => x + b * cnt) row best)
      fun r col jj => S r col jj + if c = col then (B r).getD jj 0 * cnt else 0 := by
  refine ⟨by simp [hA.len], fun col hc => ?_, fun col hc jj hj => ?_⟩
  · rw [getD_modify _ _ _ _ _ (by rw [hA.len]; exact hc)]
    split_ifs
    · rw [List.length_zipWith, hA.rowlen col hc, hB.len, min_self]
    · exact hA.rowlen col hc
  · rw [getD_modify _ _ _ _ _ (by rw [hA.len]; exact hc)]
    split_ifs with e
    · rw [getD_zipWith _ _ _ (by rw [hA.rowlen col hc, hB.len]) jj (by rw [hA.rowlen col hc]; exact hj),
        hA.rows col hc jj hj, hB.rows jj hj, pk_mul, List.map_map, pk_add W _ _ (by simp), zip_map_add]
      rfl
    · rw [hA.rows col hc jj hj]; simp

theorem cntSum_cons (col c cnt : Nat) (ser : List (Nat × Nat)) :
    cntSum col ((c, cnt) :: ser) = (if c = col then cnt else 0) + cntSum col ser := by
  unfold cntSum
  by_cases e : c = col <;> simp [List.filter_cons, e]

theorem addRow_spec (W V n C : Nat) (R : List Nat) (best : List Nat) (B : Nat → List Nat)
    (hB : Packs W V n R best B) : ∀ (ser : List (Nat × Nat)) (acc : List (List Nat)) (S : Nat → Nat → Nat → Nat),
    AccPacks W n C R acc S →
    AccPacks W n C R (addRow acc best ser) fun r col jj => S r col jj + (B r).getD jj 0 * cntSum col ser := by
  intro ser
  induction ser with
  | nil => intro acc S h; simpa [addRow, cntSum] using h
  | cons x ser ih =>
    intro acc S h
    obtain ⟨c, cnt⟩ := x
    unfold addRow
    simp only [List.foldl_cons]
    have := ih _ _ (accPacks_modify W V n C R acc S best B c cnt h hB)
    unfold addRow at this
    convert this using 1
    funext r col jj
    rw [cntSum_cons]
    split_ifs <;> ring

end Uniform2752InteriorJ3
