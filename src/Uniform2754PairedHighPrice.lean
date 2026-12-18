import Uniform2754PairedHighRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536
def replay (k q : ℕ) : ℕ :=
  match k,q with
  | 0,29 => 224301715105632514895231855
  | 0,31 => 489001421446967157969412568
  | 0,35 => 2232051536049526189341623824
  | 0,43 => 43116728127112924667639342404
  | 0,54 => 2357066458482311589637181751486
  | 0,68 => 319740231869492142028988349527074
  | 1,30 => 51763775068780212088283371
  | 1,34 => 206158079215325636797090496
  | 1,42 => 2710113628021258671837904854
  | 1,53 => 81287600054312021505064477661
  | 1,72 => 36647951166764650126094369146768
  | 2,35 => 65062211315293494946359727
  | 2,47 => 2280244368347349235204889831
  | 2,73 => 2772874736890220890499323459288
  | _,_ => 0

theorem replayFits (k : Fin 3) (q : ℕ) (h : q ∈ JoinedPrices.endpoints k) :
    replay k.val q ≤ Capped.proposed k.val q := by
  fin_cases k <;> norm_num [JoinedPrices.endpoints] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases h with rfl|rfl|rfl <;> decide +kernel


theorem restore (h : HighRow.Certified replay) : Endpoints := HighRow.old h replayFits

theorem replayNumbers :
    83014593/10^6 ≤ scale * largeBill (during (HighRow.quoted replay)) * 10^6 ∧
    scale * largeBill (during (HighRow.quoted replay)) * 10^6 ≤ 83014594/10^6 := by
  decide +kernel

theorem direct (h : HighRow.Certified replay) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 83014594/10^6 := by
  rw [scaleBill]
  have hs : 0 ≤ scale := by decide +kernel
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (HighRow.charge h) hs) (by positivity)) replayNumbers.2

theorem directCap (h : HighRow.Certified replay) :
    largeBill (during (scaled bothRate)) ≤ 84/10^6 := by
  linarith only [direct h]

theorem restoreAll (h : HighRow.Certified replay)
    (small : ∀ k (j : Fin 24), k ≠ 0 ∨ j.val ≠ 0 → Capped.Checked k (j.val+5) false) :
    JoinedPrices.Remaining := ⟨small,restore h⟩

#print axioms direct
#print axioms restoreAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
