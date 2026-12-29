import Uniform2752InteriorBandSieveAggData0
import Uniform2752InteriorBandSieveAggData1
import Uniform2752InteriorBandSieveAggData2
import Uniform2752InteriorBandSieveAggData3
import Uniform2752InteriorBandSieveAggData4
import Uniform2752InteriorBandSieveAggData5
import Uniform2752InteriorBandSieveAggData6
import Uniform2752InteriorBandSieveAggFast

/-!
`agg` by table lookup: `agg m eta g col` is the entry of `aggD (col % 7)
(col / 7) eta` at `m·129 + g` (`agg_look`). The tables are checked in the
`SieveAggData` modules by one packed identity each, with entries small
enough that no field carries.
-/

namespace Uniform2752InteriorBandSieveAggLookup
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveMinimalSparse Uniform2752InteriorBandSieveMinimalLookup
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveAggFast

def aggD (z1 e eta' : Nat) : List (Nat × Nat) :=
  match z1 with
  | 0 => Uniform2752InteriorBandSieveAggData0.tab e eta'
  | 1 => Uniform2752InteriorBandSieveAggData1.tab e eta'
  | 2 => Uniform2752InteriorBandSieveAggData2.tab e eta'
  | 3 => Uniform2752InteriorBandSieveAggData3.tab e eta'
  | 4 => Uniform2752InteriorBandSieveAggData4.tab e eta'
  | 5 => Uniform2752InteriorBandSieveAggData5.tab e eta'
  | 6 => Uniform2752InteriorBandSieveAggData6.tab e eta'
  | _ => []

theorem aggD_ok (z1 e eta' : Nat) (hz : z1 < 7) (he : e < 3) (heta : eta' < 3) :
    Desc 4386 (aggD z1 e eta') = true ∧ (aggD z1 e eta').all (fun x => decide (x.2 < 2 ^ 50)) = true ∧
    (∀ a1 < 7, (minTab z1 a1 e).all (fun x => decide (x.2 < 2 ^ 34)) = true) ∧
    encB 72 12 (aggD z1 e eta') = ((List.range 7).map fun a1 =>
      if eta a1 z1 = eta' then fee a1 z1 * encB 72 12 (minTab z1 a1 e) else 0).sum := by
  rcases (by omega : z1 = 0 ∨ z1 = 1 ∨ z1 = 2 ∨ z1 = 3 ∨ z1 = 4 ∨ z1 = 5 ∨ z1 = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Uniform2752InteriorBandSieveAggData0.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData1.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData2.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData3.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData4.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData5.tab_ok e he eta' heta
  · exact Uniform2752InteriorBandSieveAggData6.tab_ok e he eta' heta

theorem look_eq_lookT (t : Nat) : ∀ T : List (Nat × Nat), look t T = lookT t T
  | [] => rfl
  | (i, c) :: T => by simp only [look, lookT, look_eq_lookT t T]

theorem desc_of_WF : ∀ B T, WF B T = true → Desc B T = true
  | _, [] => fun _ => rfl
  | B, (i, c) :: T => fun h => by
    obtain ⟨h1, _, h3⟩ := WF_cons h
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, desc_of_WF i T h3⟩

theorem look_lt (t b : Nat) (hb : 0 < b) : ∀ T : List (Nat × Nat), T.all (fun x => decide (x.2 < b)) = true → look t T < b
  | [], _ => hb
  | (i, c) :: T, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [look]
    split
    · exact h.1
    · exact look_lt t b hb T h.2

theorem packR_sum (w n : Nat) (c : Nat → Nat) (F : Nat → Nat → Nat) : ∀ l : List Nat,
    (l.map fun a => c a * packR w (F a) n).sum = packR w (fun t => (l.map fun a => c a * F a t).sum) n
  | [] => by simp [packR_zero]
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [packR_sum w n c F l, ← packR_mul, ← packR_add]

/-- The agg tables hold the fee-weighted minimal counts. -/
theorem aggD_look (z1 e eta' t : Nat) (hz : z1 < 7) (he : e < 3) (heta : eta' < 3) (ht : t < 4386) :
    look t (aggD z1 e eta') = ((List.range 7).map fun a1 =>
      (if eta a1 z1 = eta' then fee a1 z1 else 0) * lookT t (minTab z1 a1 e)).sum := by
  obtain ⟨h1, h2, h3, h4⟩ := aggD_ok z1 e eta' hz he heta
  have hP : packR 72 (fun t => look t (aggD z1 e eta')) 4386 =
      packR 72 (fun t => ((List.range 7).map fun a1 =>
        (if eta a1 z1 = eta' then fee a1 z1 else 0) * look t (minTab z1 a1 e)).sum) 4386 := by
    rw [← encW_eq 72 4386 _ h1, ← encB_eq 72 12, h4, ← packR_sum]
    apply congrArg
    apply List.map_congr_left
    intro a1 ha1
    have hT := desc_of_WF _ _ (tab_bound z1 hz a1 (List.mem_range.mp ha1) e he)
    rw [encB_eq, encW_eq 72 4386 _ hT]
    split <;> simp
  have hfee : ∀ a1 < 7, fee a1 z1 ≤ 8001 := by
    have : ∀ z1 < 7, ∀ a1 < 7, fee a1 z1 ≤ 8001 := by decide
    exact fun a1 ha => this z1 hz a1 ha
  have hR : ∀ t < 4386, ((List.range 7).map fun a1 =>
      (if eta a1 z1 = eta' then fee a1 z1 else 0) * look t (minTab z1 a1 e)).sum < 2 ^ 72 := by
    intro t _
    have hle : ((List.range 7).map fun a1 =>
        (if eta a1 z1 = eta' then fee a1 z1 else 0) * look t (minTab z1 a1 e)).sum ≤
        ((List.range 7).map fun _ => 8001 * 2 ^ 34).sum := by
      apply Uniform2752InteriorBandSieveMinimal.sum_map_le
      intro a1 ha1
      have ha1 := List.mem_range.mp ha1
      have hl := look_lt t (2 ^ 34) (Nat.pow_pos (by decide)) _ (h3 a1 ha1)
      apply Nat.mul_le_mul
      · split
        · exact hfee a1 ha1
        · exact Nat.zero_le _
      · exact Nat.le_of_lt hl
    have : ((List.range 7).map fun _ => 8001 * 2 ^ 34).sum < 2 ^ 72 := by decide
    omega
  have hL : ∀ t < 4386, look t (aggD z1 e eta') < 2 ^ 72 := by
    intro t _
    have := look_lt t (2 ^ 50) (Nat.pow_pos (by decide)) _ h2
    have : (2 : Nat) ^ 50 < 2 ^ 72 := by decide
    omega
  have := congrArg (fun x => fieldAt 72 x t) hP
  rw [field 4386 72 _ hL t ht, field 4386 72 _ hR t ht] at this
  rw [this]
  apply congrArg
  apply List.map_congr_left
  intro a1 _
  rw [look_eq_lookT]

/-- `agg` by lookup. -/
theorem agg_look (m eta' g col : Nat) (hcol : col < 21) (hm : m < 34) (hg : g < 129) (heta : eta' < 3) :
    agg m eta' g col = look (m * 129 + g) (aggD (col % 7) (col / 7) eta') := by
  have hz : col % 7 < 7 := Nat.mod_lt _ (by decide)
  have he : col / 7 < 3 := by omega
  rw [agg_col _ _ _ _ hcol, aggD_look _ _ _ _ hz he heta (by omega)]
  apply congrArg
  apply List.map_congr_left
  intro a1 ha1
  have ha1 := List.mem_range.mp ha1
  rw [minimal_fast]
  unfold minFast
  have hc : g ≤ 128 ∧ col / 7 ≤ 2 ∧ a1 ≤ 6 ∧ col % 7 ≤ 6 := ⟨by omega, by omega, by omega, by omega⟩
  by_cases h : eta a1 (col % 7) = eta'
  · rw [if_pos h, if_pos h, if_pos hc, Nat.mul_comm]
  · rw [if_neg h, if_neg h, Nat.zero_mul]

end Uniform2752InteriorBandSieveAggLookup
