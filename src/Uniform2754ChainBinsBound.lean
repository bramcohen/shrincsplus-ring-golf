import Uniform2754ChainBinsShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

theorem slotBound (L : List Paired.Choice) (f : Paired.Choice → ℕ) :
    (∑ j : Slot L, f (L.get j.val)) ≤ (L.map f).sum := by
  have h : (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    change ((List.finRange L.length).map (f ∘ L.get)).sum = _
    rw [←List.map_map,List.map_get_finRange]
  rw [←h,←Fintype.sum_subtype_add_sum_subtype (fun j => (L.get j).shape ≠ .dark)]
  exact Nat.le_add_right _ _

theorem centerBound (u b : ℕ) :
    (∑ j : Slot (choices u b .center), unitCost false false 0 .center
      ((choices u b .center).get j.val)) ≤ 16 := by
  refine (slotBound _ (unitCost false false 0 .center)).trans ?_
  rw [choices,if_pos rfl]
  decide +kernel

theorem entryBound (u b : ℕ) :
    (∑ j : Slot (choices u b .free), unitCost false false 0 .free
      ((choices u b .free).get j.val)) ≤ 32768 := by
  refine (slotBound _ (unitCost false false 0 .free)).trans ?_
  rw [choices,if_neg (by decide)]
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  generalize starts u b = x at *
  interval_cases x <;> decide +kernel

theorem sumBound (u b k m : ℕ) :
    (∑ x : Labels u b (@sortKind k m),
       ∏ j, unitCost false false 0 (sortKind j) (runs x j)) ≤ 16^k*32768^m := by
  unfold runs
  rw [←Fintype.prod_sum (κ:=fun j : Fin k ⊕ Fin m => Slot (choices u b (sortKind j)))
    (fun j z => unitCost false false 0 (sortKind j) ((choices u b (sortKind j)).get z.val))]
  rw [Fintype.prod_sum_type]
  let F (c : Kind) := ∑ j : Slot (choices u b c), unitCost false false 0 c ((choices u b c).get j.val)
  change (∏ _i : Fin k, F .center) * (∏ _j : Fin m, F .free) ≤ _
  rw [prod_const,prod_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (centerBound u b) k)
    (Nat.pow_le_pow_left (entryBound u b) m)

theorem histBound (u b k m i : ℕ) : hist u b k m i ≤ denom b k m := by
  let N := Paths.radix b
  have h (r : Fin k ⊕ Fin m → Run) :
      (∑ z, Frame.outcome b r z) ≤ N^(k+m)*N := by
    have q (z : Fin k ⊕ Fin m → Fin N) : Frame.outcome b r z ≤ N := by
      unfold Frame.outcome admitted
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (sum_le_sum fun z _ => q z).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul]
  have e : denom b k m = (16^k*32768^m)*(N^(k+m)*N) := by
    unfold denom N
    rw [pow_add,mul_pow,mul_pow]
    ring
  rw [e]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (sumBound u b k m))
  rw [sum_mul,hist,histAt]
  apply sum_le_sum
  intro x _
  split
  · exact Nat.mul_le_mul_left _ (h _)
  exact Nat.zero_le _

theorem denomBound (b k m : ℕ) (h : k+m ≤ 8) : denom b k m < 2^256 := by
  have q := (Paths.limits b).2
  unfold denom
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul q
    (Nat.pow_le_pow_left (by omega : 16 * Paths.radix b ≤ 32768*2048) k))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32768 q) m)) ?_
  rw [mul_assoc,←pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (by decide)

theorem templateBound (j k m i : ℕ) (h : k+m ≤ 8) : template j k m i < 2^256 :=
  (histBound _ _ _ _ _).trans_lt (denomBound _ _ _ h)
#print axioms templateBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
