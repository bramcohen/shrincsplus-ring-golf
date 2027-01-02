import Uniform2752LargeFirstOrderedPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff

theorem average_histories {I H J : Type} [Fintype H] [Fintype J] [Nonempty J]
    (D : Finset I) (fits : I → J → H → Prop)
    (weight bill : I → ℚ) (price : H → ℚ) (scale : ℚ)
    (scale0 : 0 ≤ scale) (price0 : ∀ x, 0 ≤ price x)
    (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (localBill : ∀ i ∈ D, ∀ a, bill i ≤ scale * ∑ x with fits i a x, price x)
    (budget : ∀ x, (∑ i ∈ D, weight i * ((univ.filter fun a => fits i a x).card : ℚ)) ≤
      (Fintype.card J : ℚ)) :
    (∑ i ∈ D, weight i * bill i) ≤ scale * ∑ x, price x := by
  have card0 : 0 < (Fintype.card J : ℚ) := by exact_mod_cast Fintype.card_pos
  let E := D ×ˢ (univ : Finset J)
  let W := fun y : I × J => weight y.1 / (Fintype.card J : ℚ)
  have cap (x : H) : (∑ y ∈ E with fits y.1 y.2 x, W y) ≤ 1 := by
    unfold W E
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ card0,one_mul,sum_filter,sum_product]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (budget x)
    dsimp only
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have eq : (∑ y ∈ E, W y * bill y.1) = ∑ i ∈ D, weight i * bill i := by
    unfold E W
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (weight i / _),div_mul_cancel₀ _ card0.ne']
  rw [← eq]
  exact pool_histories E (fun y => fits y.1 y.2) W (fun y => bill y.1) price scale
    scale0 price0 (fun y hy => div_nonneg (weight0 y.1 (mem_product.mp hy).1) card0.le)
    (fun y hy => localBill y.1 (mem_product.mp hy).1 y.2) cap

end Tariff
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

abbrev Shuffle (t : Timeline) (c : Change) := Orders t c × Pads t c

theorem shuffle_card (t : Timeline) (c : Change) :
    Fintype.card (Shuffle t c) =
      (∏ z : Fin 11, ((t.arrivals z).val - must (compulsory c z)).factorial) *
      Fintype.card (Pads t c) := by
  rw [Fintype.card_prod]
  congr 1
  unfold Orders
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_fin]

def matchCount {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) : ℕ :=
  (univ.filter fun y : Shuffle t c => p.compatible k t r v c labels
    (p.padHistory k t c y.2 (p.reorder k t c y.1 x))).card

theorem shuffle_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D, weight i * (p.matchCount k t r (v i) c (labels i) x : ℚ)) ≤
      (Fintype.card (Shuffle t c) : ℚ)) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  letI : Nonempty (Shuffle t c) :=
    ⟨fun _ => Equiv.refl _,fun _ => (fun _ _ => false,fun _ => false)⟩
  refine average_histories D (fun i (y : Shuffle t c) x => p.compatible k t r (v i) c (labels i)
    (p.padHistory k t c y.2 (p.reorder k t c y.1 x))) weight _ _ _ (by positivity)
    (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0 ?_ budget
  intro i hi y
  rw [p.reorder_sum k q j t n (Event.path k r) c y.1
    (fun x => p.compatible k t r (v i) c (labels i) (p.padHistory k t c y.2 x))]
  rw [p.pad_sum k q j t n (Event.path k r) c y.2 (p.compatible k t r (v i) c (labels i))]
  exact p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)

end Tariff
#print axioms Tariff.average_histories
#print axioms Tariff.shuffle_card
#print axioms Tariff.shuffle_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
