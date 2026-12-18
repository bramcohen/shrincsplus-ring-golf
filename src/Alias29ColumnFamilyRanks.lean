import Alias29ColumnFamilyBounds
/- Adapted from S2795/BudVSkip and the 2758 Match/BudCode. -/
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Bud
open Counts
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
theorem card_bad {m u : Nat} (hm6 : 6 ≤ m) (hm : m ≤ u) (j k V : Nat) :
    ((wF (u + 1) (k + 3) V).filter fun v => v.count u = j ∧ foldBad m (v.getD k 0) (v.getD (k + 1) 0) (v.getD (k + 2) 0) = true).card =
      ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => (v.drop k).sum) (t := Finset.range (V + 1))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha := Finset.mem_range.mp ha
    rw [← card_badCnt, wG, ← Finset.card_product]
    refine Finset.card_bij' (fun v _ => (v.drop k, v.take k)) (fun x _ => x.2 ++ x.1) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_wF, HalfOK] at hv
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hv
      have l3 : (v.drop k).length = 3 := by rw [List.length_drop]; omega
      have g0 : (v.drop k).getD 0 0 = v.getD k 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g1 : (v.drop k).getD 1 0 = v.getD (k + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g2 : (v.drop k).getD 2 0 = v.getD (k + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hbad : foldBad m ((v.drop k).getD 0 0) ((v.drop k).getD 1 0) ((v.drop k).getD 2 0) = true := by rwa [g0, g1, g2]
      obtain ⟨b0, b1, b2⟩ := foldBad_lt hm6 hbad
      have lo : ∀ d ∈ v.drop k, d < m := fun d hd => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rwa [List.getD_eq_getElem _ _ hi] at b0
        · rwa [List.getD_eq_getElem _ _ hi] at b1
        · rwa [List.getD_eq_getElem _ _ hi] at b2
      have e := List.take_append_drop k v
      have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, e, h3]
      have ec : (v.take k).count u + (v.drop k).count u = j := by rw [← List.count_append, e, h4]
      have c0 : (v.drop k).count u = 0 := List.count_eq_zero.mpr fun h => by have := lo _ h; omega
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK]
      exact ⟨⟨⟨l3, lo, h6⟩, hbad⟩, ⟨by rw [List.length_take]; omega, fun d hd => h2 d (List.mem_of_mem_take hd), by omega⟩, by omega⟩
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := hx
      simp only [Finset.mem_filter, mem_wF, HalfOK]
      have g : ∀ i, (p ++ q).getD (k + i) 0 = q.getD i 0 := fun i => by
        rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.add_sub_cancel_left]
      refine ⟨⟨⟨by rw [List.length_append]; omega, fun d hd => ?_, by rw [List.sum_append]; omega⟩, ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.mp hd with h | h
        · exact h6 d h
        · have := h2 d h; omega
      · rw [List.count_append, h8, List.count_eq_zero.mpr fun h => by have := h2 _ h; omega, Nat.add_zero]
      · have g0 : (p ++ q).getD k 0 = q.getD 0 0 := by simpa using g 0
        rw [g0, g 1, g 2]; exact h4
      · rw [← h5, List.drop_left]; exact h3
    · intro v _; exact List.take_append_drop k v
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨-, ⟨h5, -, -⟩, -⟩ := hx
      simp only [← h5, List.drop_left, List.take_left]
  · intro v hv
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [mem_wF, HalfOK] at h
    have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, List.take_append_drop, h.2.2]
    simp only [Finset.coe_range, Set.mem_Iio]; omega

theorem sum_bad {m u j k V : Nat} (hu : 0 < u) (hj : j * u ≤ V) :
    ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) = k.choose j * foldRow m u (V - j * u) (k - j) := by
  rw [foldRow_eq hu, Finset.mul_sum]
  symm
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hb => ?_)
  · have ha := Finset.mem_range.mp ha
    rw [wG_eq, if_pos (by omega), Nat.sub_right_comm]
    ring
  · have ha := Finset.mem_range.mp ha
    have hb : ¬ a < V - j * u + 1 := fun h => hb (Finset.mem_range.mpr h)
    rw [wG_eq u, if_neg (by omega), Nat.mul_zero]

/-- A class of words by its number of largest digits. -/
theorem card_le2 {S : Finset (List Nat)} {u : Nat} (P : List Nat → Prop) [DecidablePred P] :
    (S.filter fun v => v.count u ≤ 2 ∧ P v).card = ∑ j ∈ Finset.range 3, (S.filter fun v => v.count u = j ∧ P v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => v.count u) (t := Finset.range 3)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩)
  · intro v hv
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    simp only [Finset.coe_range, Set.mem_Iio]; omega

/-- Words that the signer takes. -/
theorem words_skip {l : Nat} (hl : l < 4) : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = Alt131.NS l := by
  have hw : 2 ≤ htW l ∧ 2 * (htW l - 1) ≤ htV l ∧ 6 ≤ Fold.foldM l ∧ Fold.foldM l ≤ htW l - 1 ∧ Fold.foldA l + 3 = htL l := by interval_cases l <;> decide
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have jl : ∀ j ∈ Finset.range 3, j * (htW l - 1) ≤ htV l := fun j hj => (Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)).trans w2
  have e1 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True).card =
      ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_getD (by omega) _ _ _ (Nat.sub_le _ _), ← (wG_eq (htW l - 1) (htL l) j (htV l)).trans (if_pos (jl j hj)), wG, Nat.sub_add_cancel (by omega)]
    simp only [and_true]
  have e2 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ ¬ Fold.FoldOK l v).card =
      ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← sum_bad (by omega) (jl j hj), ← card_bad w3 w4, Nat.sub_add_cancel (by omega), w5]
    refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
    unfold Fold.FoldOK foldBad
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    tauto
  have e3 := Finset.card_filter_add_card_filter_not (s := (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True) (fun v => Fold.FoldOK l v)
  rw [Finset.filter_filter, Finset.filter_filter] at e3
  simp only [and_true] at e1 e3
  have e4 : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true) = (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v :=
    Finset.filter_congr fun v _ => skipOK_iff l v
  have := skip_rows l hl
  rw [e4]; omega

/-- Word numbers that the signer takes. -/
theorem ranks_skip {l : Nat} (hl : l < 4) : ((Finset.range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true).card = Alt131.NS l := by
  rw [← words_skip hl]
  have hb := unrankWots_bij hl
  refine Finset.card_bij (fun r _ => unrankWots l r) (fun r hr => ?_) (fun r hr r' hr' h => ?_) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (hb.1 (Finset.mem_range.mp h1)), h2⟩
  · exact hb.2.1 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_range.mp (Finset.mem_filter.mp hr').1) h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr, rfl⟩ := hb.2.2 ((mem_wF _ _ _ _).mp h1)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h2⟩, rfl⟩

theorem hWotsX_eq (u : BitVec 256) : hWotsX u = u.toNat % 2 ^ 144 := by rw [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]


#print axioms ranks_skip

end Bud
end Alias29.Images.FieldTree.Sr
