import Uniform2752InteriorBandSieveAggLookup
import Uniform2752InteriorBandSieveBinsFast

/-!
`bins(i)` rows as packed numbers, for checking literal bins tables.
`rowN i M eta col` holds `bins i M eta low col` in field `low` (288 bits a
field, `bins_row`), for `M < 34`, `eta < 3`, `col < 21`, `i ≤ 33`. It reads
`agg` from the packed agg tables, the gaps from their column sums, and
weights each gap by `wtN i g`, the packed erasure weights.
-/

namespace Uniform2752InteriorBandSieveBinsPack
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveAggLookup
open Uniform2752InteriorBandSieveAggFast Uniform2752InteriorBandSieveBinsFast

@[irreducible] def W2 : Nat := 288

theorem W2_eq : W2 = 288 := by unfold W2; rfl

/-- A number below `2^(w·n)` is the packing of its fields. -/
theorem packR_fields (w : Nat) : ∀ (n x : Nat), x < 2 ^ (w * n) → packR w (fun t => fieldAt w x t) n = x
  | 0, x, h => by simp at h; simp [packR, h]
  | n + 1, x, h => by
    simp only [packR]
    have hs : ∀ s, fieldAt w x (s + 1) = fieldAt w (x >>> w) s := by
      intro s
      unfold fieldAt
      rw [Nat.mul_succ, Nat.add_comm (w * s) w, Nat.shiftRight_add]
    rw [packR_congr w n _ _ (fun s _ => hs s), packR_fields w n (x >>> w) ?_]
    · unfold fieldAt
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_add_div x _
    · rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      rw [Nat.mul_succ, Nat.add_comm] at h
      exact h

theorem sum_const (n c : Nat) : ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]

theorem pow_bound (n k a b : Nat) (hn : n < 2 ^ k) (hb : k + a ≤ b) : n * 2 ^ a < 2 ^ b :=
  Nat.lt_of_lt_of_le (by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide)))
    (Nat.pow_le_pow_right (by decide) hb)

/-! ## agg -/

@[irreducible] def aggN (eta' col : Nat) : Nat := encB 72 12 (aggD (col % 7) (col / 7) eta')

theorem aggD_small (eta' col t : Nat) (hcol : col < 21) (heta : eta' < 3) :
    look t (aggD (col % 7) (col / 7) eta') < 2 ^ 50 :=
  look_lt t _ (Nat.pow_pos (by decide)) _ (aggD_ok _ _ _ (Nat.mod_lt _ (by decide)) (by omega) heta).2.1

/-- The agg value of size `m`, gap `g`. -/
def aval (eta' col m g : Nat) : Nat := fieldAt 72 (sliceN 72 (aggN eta' col) (m * 129) 129) g

theorem aval_eq (eta' col m g : Nat) (hcol : col < 21) (hm : m < 34) (hg : g < 129) (heta : eta' < 3) :
    aval eta' col m g = agg m eta' g col := by
  unfold aval aggN
  have hD := (aggD_ok _ _ _ (Nat.mod_lt col (by decide)) (show col / 7 < 3 by omega) heta).1
  rw [field_slice 72 _ _ _ _ (by decide) hg, encB_eq, encW_eq 72 4386 _ hD,
    field 4386 72 _ (fun t _ => Nat.lt_trans (aggD_small eta' col t hcol heta) (by decide)) _ (by omega),
    agg_look _ _ _ _ hcol hm hg heta]

/-! ## Gaps -/

def gsumN (m eta' : Nat) : Nat := ((List.range 21).map fun col => sliceN 72 (aggN eta' col) (m * 129) 129).sum

theorem slice_pack (eta' col m : Nat) :
    sliceN 72 (aggN eta' col) (m * 129) 129 = packR 72 (fun g => aval eta' col m g) 129 := by
  unfold aval
  exact (packR_fields 72 129 _ (by unfold sliceN; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))).symm

theorem gsum_field (m eta' g : Nat) (hm : m < 34) (hg : g < 129) (heta : eta' < 3) :
    fieldAt 72 (gsumN m eta') g = ((List.range 21).map fun col => agg m eta' g col).sum := by
  unfold gsumN
  have h1 : ((List.range 21).map fun col => sliceN 72 (aggN eta' col) (m * 129) 129) =
      (List.range 21).map fun col => 1 * packR 72 (fun g => aval eta' col m g) 129 := by
    apply List.map_congr_left
    intro col _
    rw [slice_pack, Nat.one_mul]
  rw [h1, packR_sum 72 129 (fun _ => 1) (fun col g => aval eta' col m g)]
  have hb : ∀ t < 129, ((List.range 21).map fun col => 1 * aval eta' col m t).sum < 2 ^ 72 := by
    intro t ht
    have hle : ((List.range 21).map fun col => 1 * aval eta' col m t).sum ≤ ((List.range 21).map fun _ => 2 ^ 50).sum := by
      apply Uniform2752InteriorBandSieveMinimal.sum_map_le
      intro col hc
      have hc := List.mem_range.mp hc
      rw [Nat.one_mul, aval_eq _ _ _ _ hc hm ht heta, agg_look _ _ _ _ hc hm ht heta]
      exact Nat.le_of_lt (aggD_small _ _ _ hc heta)
    have : ((List.range 21).map fun _ => (2 : Nat) ^ 50).sum < 2 ^ 72 := by
      rw [sum_const]; exact pow_bound 21 5 50 72 (by decide) (by decide)
    omega
  rw [field 129 72 (fun t => ((List.range 21).map fun col => 1 * aval eta' col m t).sum) hb g hg]
  apply congrArg
  apply List.map_congr_left
  intro col hc
  rw [Nat.one_mul, aval_eq _ _ _ _ (List.mem_range.mp hc) hm hg heta]

def gapListN (m eta' : Nat) : List Nat :=
  (List.range 129).filter fun g => !(m == 3 && g == 0) && (fieldAt 72 (gsumN m eta') g != 0)

theorem gapList_N (m eta' : Nat) (hm : m < 34) (heta : eta' < 3) : gapList m eta' = gapListN m eta' := by
  unfold gapList gapListN
  apply List.filter_congr
  intro g hg
  have hg := List.mem_range.mp hg
  unfold gapHas
  rw [any_eq, gsum_field _ _ _ hm hg heta]

/-! ## Rows -/

/-- The packed erasure weights of gap `g`. -/
@[irreducible] def wtN (i g : Nat) : Nat := packR W2 (wt (erasV i) g) 129

def rowSum (i M eta' col : Nat) : Nat :=
  ((List.range 129).map fun g => if i ≤ g then aval eta' col (M - i) g * wtN i g else 0).sum

def rowN (i M eta' col : Nat) : Nat :=
  if i ≤ M ∧ (gapListN M eta').isEmpty = false then
    rowSum i M eta' col % 2 ^ (W2 * ((gapListN M eta').foldl max 0 + 1))
  else 0

theorem getD_le_sum : ∀ (E : List Nat) (d : Nat), E.getD d 0 ≤ E.sum
  | [], _ => by simp
  | x :: E, 0 => by simp
  | x :: E, d + 1 => by
    simp only [List.getD_cons_succ, List.sum_cons]
    have := getD_le_sum E d
    omega

theorem sum_getD : ∀ E : List Nat, ((List.range E.length).map fun d => E.getD d 0).sum = E.sum
  | [] => rfl
  | x :: E => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rw [show ((fun d => (x :: E).getD d 0) ∘ Nat.succ) = fun d => E.getD d 0 from funext fun d => rfl,
      sum_getD E]
    rfl

theorem wt_le (E : List Nat) (hE : E.length = 129) (g low : Nat) : wt E g low ≤ E.sum := by
  unfold wt
  split
  · rw [← sum_getD E, hE]
    apply Uniform2752InteriorBandSieveMinimal.sum_map_le
    intro d _
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · split
    · exact getD_le_sum E _
    · exact Nat.zero_le _

theorem erasV_small : ∀ i < 34, (erasV i).sum < 2 ^ 224 := by decide +kernel

theorem fieldAt_zero (w t : Nat) : fieldAt w 0 t = 0 := by simp [fieldAt]

/-- The rows hold `bins`. -/
theorem bins_row (i M eta' low col : Nat) (hi : i < 34) (hM : M < 34) (heta : eta' < 3) (hcol : col < 21)
    (hlow : low < 129) : bins i M eta' low col = fieldAt W2 (rowN i M eta' col) low := by
  unfold bins keyIn maxGap rowN
  rw [gapList_N M eta' hM heta]
  by_cases h : i ≤ M ∧ (gapListN M eta').isEmpty = false
  · rw [if_pos h, field_mod W2 _ _ _ (by rw [W2_eq]; decide)]
    have hk : (!(gapListN M eta').isEmpty) = true := by simp [h.2]
    by_cases hl : low ≤ (gapListN M eta').foldl max 0
    · rw [if_pos ⟨h.1, hk, hl⟩, if_pos (by omega)]
      -- the packed row is the packing of the weighted sums
      have hrow : rowSum i M eta' col = packR W2 (fun low => ((List.range 129).map fun g =>
          (if i ≤ g then aval eta' col (M - i) g else 0) * wt (erasV i) g low).sum) 129 := by
        unfold rowSum
        rw [← packR_sum W2 129 (fun g => if i ≤ g then aval eta' col (M - i) g else 0) (fun g => wt (erasV i) g)]
        apply congrArg
        apply List.map_congr_left
        intro g _
        unfold wtN
        split <;> simp
      have hb : ∀ t < 129, ((List.range 129).map fun g =>
          (if i ≤ g then aval eta' col (M - i) g else 0) * wt (erasV i) g t).sum < 2 ^ W2 := by
        intro t ht
        have hle : ((List.range 129).map fun g =>
            (if i ≤ g then aval eta' col (M - i) g else 0) * wt (erasV i) g t).sum ≤
            ((List.range 129).map fun _ => 2 ^ 50 * 2 ^ 224).sum := by
          apply Uniform2752InteriorBandSieveMinimal.sum_map_le
          intro g hg
          have hg := List.mem_range.mp hg
          apply Nat.mul_le_mul
          · split
            · rw [aval_eq _ _ _ _ hcol (by omega) hg heta, agg_look _ _ _ _ hcol (by omega) hg heta]
              exact Nat.le_of_lt (aggD_small _ _ _ hcol heta)
            · exact Nat.zero_le _
          · exact Nat.le_trans (wt_le _ (erasV_length i) g t) (Nat.le_of_lt (erasV_small i hi))
        have : ((List.range 129).map fun _ => (2 : Nat) ^ 50 * 2 ^ 224).sum < 2 ^ W2 := by
          rw [sum_const, W2_eq, ← Nat.pow_add]; exact pow_bound 129 8 274 288 (by decide) (by decide)
        omega
      rw [hrow, field 129 W2 (fun t => ((List.range 129).map fun g =>
          (if i ≤ g then aval eta' col (M - i) g else 0) * wt (erasV i) g t).sum) hb low hlow]
      apply congrArg
      apply List.map_congr_left
      intro g hg
      have hg := List.mem_range.mp hg
      split
      · rw [inner_eq, aval_eq _ _ _ _ hcol (by omega) hg heta, Nat.mul_comm]
      · simp
    · rw [if_neg (fun h' => hl h'.2.2), if_neg (by omega)]
  · rw [if_neg h, fieldAt_zero, if_neg]
    intro h'
    exact h ⟨h'.1, by simpa using h'.2.1⟩

end Uniform2752InteriorBandSieveBinsPack
