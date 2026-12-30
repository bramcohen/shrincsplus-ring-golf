import RetainEmptyOverlap2752
import RetainEmptyDot2752
import RetainEmptyDirect2752
import RetainTableReaders2752
import RetainReverseFee2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752 RetainPacked2752.Products Sources.WalkDots
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 65536

theorem emptyPrice (q : ℕ) (H : ReaderHints) (v : ℕ) (hv : v < 16) :
    ranksAt (packedTables q H) 0 0 0 v 0 = if v=15 then 2^500 else 0 := by
  have eq : ranksAt (packedTables q H) 0 0 0 =
      fun w j => directRank (2^500) 0 (LightMaskList.maskOf w) 0 0 j := by
    rw [← checkedRank_eq]
    rfl
  exact (congrFun (congrFun eq v) 0).trans (emptyDirect v hv)

theorem emptyFee (q : ℕ) (H : ReaderHints) (d : Fin 4) (m r : ℕ) (ledger : List (List ℕ)) :
    reverseFee q ledger (packedTables q H) d m r q 0 0 0 0 q =
      tariffCeil q q (emptyDot q (2^500)
        (intervalTickets q (packedTables q H) d m r q 0 0 q) (RetainPacked2752.basePrice ledger)) := by
  rw [reverseFee, if_pos (by omega), reverseNum_eq]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero]
  rw [emptyDot_eq _ _ _ _ _ (emptyPrice q H)]

theorem emptyNarrow (q : ℕ) (hq : q ≤ 12) (H : ReaderHints) (d : Fin 4)
    (m r : ℕ) (ledger : List (List ℕ)) (f g : RetainPacked2752.Panel) (t : ℕ → ℕ)
    (hf : ∀ n i, n ≤ q → i ≤ n → (packedTables q H).front d m r q false n i = f n i)
    (hg : ∀ n i, n ≤ q → i ≤ n → (packedTables q H).rear r 0 15 false 0 n i = g n i)
    (ht : ∀ i, i ≤ q → RetainPacked2752.basePrice ledger 0 i = t i) :
    reverseFee q ledger (packedTables q H) d m r q 0 0 0 0 q =
      tariffCeil q q (emptyDot q (2^500)
        (fun _ _ y => Overlap.clipped q q y 0 (fun _ => f) (fun _ => g)) (fun _ => t)) := by
  rw [emptyFee, emptyDot, emptyDot]
  apply congrArg (tariffCeil q q)
  apply congrArg ((2^500 : ℕ) * ·)
  apply Overlap.on_range
  intro i hi
  rw [ht i (by omega)]
  apply congrArg (· * t i)
  unfold intervalTickets
  apply Overlap.narrowClipped _ _ hq _ _ _ _ hf
  exact hg

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
