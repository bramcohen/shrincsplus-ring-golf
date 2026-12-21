import Uniform2754OrderedDebits
import Uniform2754HighEndpointDebit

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

variable (proj : Selector) (dropped : Omission)
    (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ)

def ProjectedCells : Prop :=
  ∀ k e j m, Link.Cell k e j m → proj k (e+1) j m →
    Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20

theorem projected_cells {T M O} (hp : Link.ProjectedSound proj T M)
    (hb : Link.BookedCovers proj T M O) : ProjectedCells proj := by
  intro k e j m hc h
  have q := hb k e j m hc
  rw [if_pos h] at q
  exact (hp k e j m hc h).trans q

theorem endpoint_debit (hp : ProjectedCells proj) (hm : ShortMenu proj)
    (hr : RetainedBound proj dropped fallback) :
    Link.EndpointPricedDebit proj (exceptions dropped) := by
  have key (k : Fin 3) (e j : ℕ) (m : Fin 9) (hc : Link.Cell k e j m) :
      Link.cellWeight k e j * (Link.physCost k (e+1) j m -
        (if proj k (e+1) j m then 0 else exceptions dropped k (e+1) j m)) ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20 := by
    split
    · rename_i h
      rw [sub_zero]
      exact hp k e j m hc h
    rename_i h
    have u := perCell proj dropped fallback k (e+1) j m (by omega) hc h hm hr
    rw [Nat.add_sub_cancel] at u
    apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2^20)).mpr
    rw [mul_sub,sub_mul]
    exact sub_le_iff_le_add.mpr u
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

#print axioms endpoint_debit
end
end Uniform2754.PriceBridge.OrderedReserve
