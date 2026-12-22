import Uniform2754OrderedDelta

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


open _root_.Uniform2754.PriceBridge (proj)
open Short2755.Primary.RootGame.Alias29.Reentry

def netDelta (S : Schedule) (δ : Delta) (k : Fin 3) (e j : ℕ) (m : Fin 9) :=
  Link.cellWeight k e j * (Link.physCost k (e+1) j m -
    exceptions (discard S) k (e+1) j m) ≤
    (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20 +
      Link.cellWeight k e j * (if j < 32 then δ k (e+1) j m else 0)

def DeltaPriced : Prop :=
  ∃ (S : Schedule) (δ : Delta), (∀ k n j m, 0 ≤ δ k n j m) ∧ deltaTotal δ ≤ 993375 / 2^20 ∧
    ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → netDelta S δ k e j m

theorem delta_cell {S : Schedule} {δ : Delta} (hp : ProjectedCells proj)
    (nn : ∀ k n j m, 0 ≤ δ k n j m)
    (hn : ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → netDelta S δ k e j m)
    (k : Fin 3) (e j : ℕ) (m : Fin 9) (hc : Link.Cell k e j m)
    (hw : 0 < Link.cellWeight k e j) :
    Link.physCost k (e+1) j m ≤
      EndTable.endPrice (Link.cellWeight k e j) k.val (e+1) j m.val +
        (if j < 32 then δ k (e+1) j m else 0) +
        extra proj (discard S) k (e+1) j m := by
  rw [extra,Nat.add_sub_cancel]
  by_cases h : proj k (e+1) j m
  · rw [if_neg (show ¬ (Link.Cell k e j m ∧ ¬ proj k (e+1) j m) from fun r => r.2 h),add_zero]
    refine (Link.le_endPrice_of_weighted hw (hp k e j m hc h)).trans (le_add_of_nonneg_right ?_)
    split
    · exact nn ..
    exact le_rfl
  rw [if_pos (show Link.Cell k e j m ∧ ¬ proj k (e+1) j m from ⟨hc,h⟩),← sub_le_iff_le_add,← sub_le_iff_le_add]
  apply Link.le_endPrice_of_weighted hw
  rw [mul_sub,sub_le_iff_le_add]
  exact hn k e j m hc h

#print axioms delta_cell
end
end Uniform2754.PriceBridge.OrderedReserve
