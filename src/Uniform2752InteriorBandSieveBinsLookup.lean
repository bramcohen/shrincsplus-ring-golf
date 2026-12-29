import Uniform2752InteriorBandSieveBinsData0
import Uniform2752InteriorBandSieveBinsData1
import Uniform2752InteriorBandSieveBinsData2
import Uniform2752InteriorBandSieveBinsData3
import Uniform2752InteriorBandSieveBinsData4
import Uniform2752InteriorBandSieveBinsData5
import Uniform2752InteriorBandSieveBinsData6
import Uniform2752InteriorBandSieveBinsData7
import Uniform2752InteriorBandSieveBinsData8
import Uniform2752InteriorBandSieveBinsData9
import Uniform2752InteriorBandSieveBinsData10
import Uniform2752InteriorBandSieveBinsData11
import Uniform2752InteriorBandSieveBinsData12
import Uniform2752InteriorBandSieveBinsData13
import Uniform2752InteriorBandSieveBinsData14
import Uniform2752InteriorBandSieveBinsData15
import Uniform2752InteriorBandSieveBinsData16
import Uniform2752InteriorBandSieveBinsData17
import Uniform2752InteriorBandSieveBinsData18
import Uniform2752InteriorBandSieveBinsData19
import Uniform2752InteriorBandSieveBinsData20
import Uniform2752InteriorBandSieveBinsData21
import Uniform2752InteriorBandSieveBinsData22
import Uniform2752InteriorBandSieveBinsData23
import Uniform2752InteriorBandSieveBinsData24
import Uniform2752InteriorBandSieveBinsData25
import Uniform2752InteriorBandSieveBinsData26
import Uniform2752InteriorBandSieveBinsData27
import Uniform2752InteriorBandSieveBinsData28
import Uniform2752InteriorBandSieveBinsData29
import Uniform2752InteriorBandSieveBinsData30
import Uniform2752InteriorBandSieveBinsData31
import Uniform2752InteriorBandSieveBinsData32
import Uniform2752InteriorBandSieveBinsData33

/-!
`bins(i)` by table lookup, for consumers. `binsFast i M eta low col` reads the
literal tables of the `SieveBinsData` modules, and `bins_eq` says it is the
reference `bins` at every argument. Each table is checked against the
reference by its own kernel computation (`rows_good`), so the tables can be
replaced without touching anything that uses `bins_eq`.
-/

namespace Uniform2752InteriorBandSieveBinsLookup
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveBinsTab Uniform2752InteriorBandSieveAggFast

noncomputable def binsD : Nat → Rows
  | 0 => Uniform2752InteriorBandSieveBinsData0.rows
  | 1 => Uniform2752InteriorBandSieveBinsData1.rows
  | 2 => Uniform2752InteriorBandSieveBinsData2.rows
  | 3 => Uniform2752InteriorBandSieveBinsData3.rows
  | 4 => Uniform2752InteriorBandSieveBinsData4.rows
  | 5 => Uniform2752InteriorBandSieveBinsData5.rows
  | 6 => Uniform2752InteriorBandSieveBinsData6.rows
  | 7 => Uniform2752InteriorBandSieveBinsData7.rows
  | 8 => Uniform2752InteriorBandSieveBinsData8.rows
  | 9 => Uniform2752InteriorBandSieveBinsData9.rows
  | 10 => Uniform2752InteriorBandSieveBinsData10.rows
  | 11 => Uniform2752InteriorBandSieveBinsData11.rows
  | 12 => Uniform2752InteriorBandSieveBinsData12.rows
  | 13 => Uniform2752InteriorBandSieveBinsData13.rows
  | 14 => Uniform2752InteriorBandSieveBinsData14.rows
  | 15 => Uniform2752InteriorBandSieveBinsData15.rows
  | 16 => Uniform2752InteriorBandSieveBinsData16.rows
  | 17 => Uniform2752InteriorBandSieveBinsData17.rows
  | 18 => Uniform2752InteriorBandSieveBinsData18.rows
  | 19 => Uniform2752InteriorBandSieveBinsData19.rows
  | 20 => Uniform2752InteriorBandSieveBinsData20.rows
  | 21 => Uniform2752InteriorBandSieveBinsData21.rows
  | 22 => Uniform2752InteriorBandSieveBinsData22.rows
  | 23 => Uniform2752InteriorBandSieveBinsData23.rows
  | 24 => Uniform2752InteriorBandSieveBinsData24.rows
  | 25 => Uniform2752InteriorBandSieveBinsData25.rows
  | 26 => Uniform2752InteriorBandSieveBinsData26.rows
  | 27 => Uniform2752InteriorBandSieveBinsData27.rows
  | 28 => Uniform2752InteriorBandSieveBinsData28.rows
  | 29 => Uniform2752InteriorBandSieveBinsData29.rows
  | 30 => Uniform2752InteriorBandSieveBinsData30.rows
  | 31 => Uniform2752InteriorBandSieveBinsData31.rows
  | 32 => Uniform2752InteriorBandSieveBinsData32.rows
  | 33 => Uniform2752InteriorBandSieveBinsData33.rows
  | _ => []

theorem binsD_good (i : Nat) (hi : i < 34) : good i (binsD i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Uniform2752InteriorBandSieveBinsData0.rows_good
  · exact Uniform2752InteriorBandSieveBinsData1.rows_good
  · exact Uniform2752InteriorBandSieveBinsData2.rows_good
  · exact Uniform2752InteriorBandSieveBinsData3.rows_good
  · exact Uniform2752InteriorBandSieveBinsData4.rows_good
  · exact Uniform2752InteriorBandSieveBinsData5.rows_good
  · exact Uniform2752InteriorBandSieveBinsData6.rows_good
  · exact Uniform2752InteriorBandSieveBinsData7.rows_good
  · exact Uniform2752InteriorBandSieveBinsData8.rows_good
  · exact Uniform2752InteriorBandSieveBinsData9.rows_good
  · exact Uniform2752InteriorBandSieveBinsData10.rows_good
  · exact Uniform2752InteriorBandSieveBinsData11.rows_good
  · exact Uniform2752InteriorBandSieveBinsData12.rows_good
  · exact Uniform2752InteriorBandSieveBinsData13.rows_good
  · exact Uniform2752InteriorBandSieveBinsData14.rows_good
  · exact Uniform2752InteriorBandSieveBinsData15.rows_good
  · exact Uniform2752InteriorBandSieveBinsData16.rows_good
  · exact Uniform2752InteriorBandSieveBinsData17.rows_good
  · exact Uniform2752InteriorBandSieveBinsData18.rows_good
  · exact Uniform2752InteriorBandSieveBinsData19.rows_good
  · exact Uniform2752InteriorBandSieveBinsData20.rows_good
  · exact Uniform2752InteriorBandSieveBinsData21.rows_good
  · exact Uniform2752InteriorBandSieveBinsData22.rows_good
  · exact Uniform2752InteriorBandSieveBinsData23.rows_good
  · exact Uniform2752InteriorBandSieveBinsData24.rows_good
  · exact Uniform2752InteriorBandSieveBinsData25.rows_good
  · exact Uniform2752InteriorBandSieveBinsData26.rows_good
  · exact Uniform2752InteriorBandSieveBinsData27.rows_good
  · exact Uniform2752InteriorBandSieveBinsData28.rows_good
  · exact Uniform2752InteriorBandSieveBinsData29.rows_good
  · exact Uniform2752InteriorBandSieveBinsData30.rows_good
  · exact Uniform2752InteriorBandSieveBinsData31.rows_good
  · exact Uniform2752InteriorBandSieveBinsData32.rows_good
  · exact Uniform2752InteriorBandSieveBinsData33.rows_good

/-- `bins(i)[(M, eta)]` at row `low`, column `col`, by lookup. -/
noncomputable def binsFast (i M eta' low col : Nat) : Nat :=
  if i < 34 ∧ M < 34 ∧ eta' < 3 ∧ col < 21 ∧ low < 129 then binsLook (binsD i) M eta' low col else 0

theorem eta_le (a1 z1 : Nat) : eta a1 z1 ≤ 2 := by
  unfold eta; split <;> split <;> omega

theorem gapHas_false (m eta' g : Nat) (h : 34 ≤ m ∨ 3 ≤ eta') : gapHas m eta' g = false := by
  unfold gapHas
  simp only [Bool.and_eq_false_iff, List.any_eq_false, List.mem_range, Bool.not_eq_true, bne_eq_false_iff_eq,
    beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff]
  right
  intro a1 _ z1 _ e _
  rcases h with h | h
  · right; exact minimal_big h
  · left; have := eta_le a1 z1; omega

theorem keyIn_false (m eta' : Nat) (h : 34 ≤ m ∨ 3 ≤ eta') : keyIn m eta' = false := by
  unfold keyIn gapList
  rw [List.filter_congr (q := fun _ => false) (fun g _ => gapHas_false m eta' g h)]
  simp

theorem foldl_max_lt (b : Nat) : ∀ (l : List Nat) (a : Nat), a < b → (∀ x ∈ l, x < b) → l.foldl max a < b
  | [], a, ha, _ => ha
  | x :: l, a, ha, h => by
    simp only [List.foldl_cons]
    apply foldl_max_lt b l
    · have := h x (List.mem_cons_self ..); omega
    · intro y hy; exact h y (List.mem_cons_of_mem _ hy)

theorem maxGap_lt (m eta' : Nat) : maxGap m eta' < 129 := by
  unfold maxGap gapList
  apply foldl_max_lt 129 _ 0 (by decide)
  intro x hx
  exact List.mem_range.mp (List.mem_filter.mp hx).1

theorem sum_map_zero {α : Type} (f : α → Nat) : ∀ l : List α, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), sum_map_zero f l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem agg_big (m eta' g col : Nat) (hcol : 21 ≤ col) : agg m eta' g col = 0 := by
  unfold agg boxSum
  apply sum_map_zero
  intro a1 _
  apply sum_map_zero
  intro z1 hz1
  apply sum_map_zero
  intro e he
  have := List.mem_range.mp hz1
  have := List.mem_range.mp he
  show (if eta a1 z1 = eta' ∧ 7 * e + z1 = col then minimal m g a1 z1 e * fee a1 z1 else 0) = 0
  rw [if_neg (by omega)]

/-- The tables hold `bins`. -/
theorem bins_eq (i M eta' low col : Nat) : bins i M eta' low col = binsFast i M eta' low col := by
  unfold binsFast
  by_cases h : i < 34 ∧ M < 34 ∧ eta' < 3 ∧ col < 21 ∧ low < 129
  · rw [if_pos h]
    exact bins_of_good i _ (binsD_good i h.1) M eta' low col h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · rw [if_neg h]
    unfold bins
    by_cases hk : i ≤ M ∧ keyIn M eta' = true ∧ low ≤ maxGap M eta'
    · rw [if_pos hk]
      obtain ⟨h1, h2, h3⟩ := hk
      have hM : M < 34 := Decidable.byContradiction fun hM => by
        rw [keyIn_false M eta' (Or.inl (by omega))] at h2; exact Bool.false_ne_true h2
      have he : eta' < 3 := Decidable.byContradiction fun he => by
        rw [keyIn_false M eta' (Or.inr (by omega))] at h2; exact Bool.false_ne_true h2
      have hl : low < 129 := Nat.lt_of_le_of_lt h3 (maxGap_lt M eta')
      have hc : 21 ≤ col := by omega
      apply sum_map_zero
      intro g _
      split
      · apply sum_map_zero
        intro d _
        split
        · rw [agg_big _ _ _ _ hc, Nat.zero_mul]
        · rfl
      · rfl
    · rw [if_neg hk]

end Uniform2752InteriorBandSieveBinsLookup
