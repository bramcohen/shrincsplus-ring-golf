import Uniform2754OrderedPoolScheduled
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch


def net (S : Schedule) (k : Fin 3) (e j : ℕ) (m : Fin 9) :=
  Link.cellWeight k e j * (Link.physCost k (e+1) j m - exceptions (discard S) k (e+1) j m) ≤
    (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20

def NetPriced : Prop :=
  ∃ S : Schedule, ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → net S k e j m

variable {S : Schedule} {k : Fin 3} {e j : ℕ} {m : Fin 9} {R : ℚ}

theorem net_of_piece (bound : Link.physCost k (e+1) j m ≤
    Load.unitCap k * R + exceptions (discard S) k (e+1) j m)
    (fit : Link.cellWeight k e j * Load.unitCap k * R ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) : net S k e j m := by
  have hw : 0 ≤ Link.cellWeight k e j := by
    unfold Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  rw [mul_assoc] at fit
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr bound) hw).trans fit

theorem net_direct (bound : Link.physCost k (e+1) j m ≤ Load.unitCap k * R)
    (fit : Link.cellWeight k e j * Load.unitCap k * R ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) : net S k e j m := by
  apply net_of_piece _ fit
  refine bound.trans (le_add_of_nonneg_right ?_)
  unfold exceptions OrderedViews.debit
  apply mul_nonneg (Load.capPos _)
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (Nat.cast_nonneg _)

theorem net_reviewed (short : m.val < 8)
    (bound : Reviewed k (e+1) j m (discard S k (e+1) j m) R)
    (fit : Link.cellWeight k e j * Load.unitCap k * R ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) : net S k e j m :=
  net_of_piece (clippedPiece k (e+1) j m (cuts j) _ short R bound) fit

theorem endpoint_net (hp : ProjectedCells proj)
    (hn : ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → net S k e j m) :
    Link.EndpointPricedDebit proj (exceptions (discard S)) := by
  have key (k : Fin 3) (e j : ℕ) (m : Fin 9) (hc : Link.Cell k e j m) :
      Link.cellWeight k e j * (Link.physCost k (e+1) j m -
        (if proj k (e+1) j m then 0 else exceptions (discard S) k (e+1) j m)) ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20 := by
    split
    · rename_i h
      rw [sub_zero]
      exact hp k e j m hc h
    rename_i h
    exact hn k e j m hc h
  constructor
  · intro k e he hw j lo hi m
    have h := key k e j m ⟨Or.inl ⟨he,lo,hi⟩,Or.inl (by omega)⟩
    rw [Link.cellWeight,if_pos hi] at h
    apply sub_le_iff_le_add.mp
    exact Link.le_endPrice_of_weighted (lt_of_le_of_ne (weightBy_nonneg _ _ _) (Ne.symm hw)) h
  intro k e he hw j lo hi m sz
  have h := key k e j m ⟨Or.inr ⟨he,lo,hi⟩,sz⟩
  rw [Link.cellWeight,if_neg (not_lt.mpr lo)] at h
  apply sub_le_iff_le_add.mp
  exact Link.le_endPrice_of_weighted (lt_of_le_of_ne (weightBy_nonneg _ _ _) (Ne.symm hw)) h

#print axioms endpoint_net
#print axioms net_direct
#print axioms net_reviewed
end
end Uniform2754.PriceBridge.OrderedReserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.PriceBridge.OrderedReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open _root_.Uniform2754.PriceBridge (proj)

theorem pool_net (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : NetPriced) (ht : OneTerminal)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) * 10^6 + (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G (coarseBase p) endpointPriceFine last lastF + 1886773 / 2^20 := by
  obtain ⟨S,h⟩ := hr
  let D := _root_.Uniform2754.PriceBridge.OrderedReserve.discard S
  have price := endpoint_net hp h
  have all := pool_debit proj D G p last lastF price gap start shortFine other short
  have budgeted := _root_.Uniform2754.PriceBridge.OrderedReserve.program
    proj D G (coarseBase p) endpointPriceFine last lastF (last_of_one ht) (schedule_paid S proj)
  exact le_trans (add_le_add ((le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)).mp all) le_rfl) budgeted

#print axioms pool_net
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
