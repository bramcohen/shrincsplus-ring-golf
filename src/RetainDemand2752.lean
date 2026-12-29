import RetainDemandRead2752
import RetainShiftPack2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
open PhysicalSum.ChainRim.PackedRow.MenuDP (finalRows)
open PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752 (rearTwo rearFour)
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift (finalRows4)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem packedFront (hint : ℕ → RetainDemand2752.Hint) (D r q b m : ℕ) (big : Bool)
    (d : Fin 4) (n i : ℕ) (hq : q ≤ 28) (hd : D ≤ 31) (hn : n ≤ D) (hi : i ≤ n) :
    earlyBlock r q d b (LightMaskList.maskOf m) big n i =
      RetainDemand2752.frontRead hint D r q (Ordinary2754.cap q) b m big d n i := by
  rw [earlyBlock_eq, RetainDemand2752.frontRead_eq _ _ _ _ _ _ _ _ _ _ _ hq hd hn hi]

theorem packedTwo (hint : RetainDemand2752.Hint) (D q l m : ℕ) (big : Bool)
    (n s i : ℕ) (hq : q ≤ 28) (hd : D ≤ 31) (hm : m < 16) (hl : l ≤ q)
    (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    finalRows q l (LightMaskList.maskOf m) big n s i =
      RetainDemand2752.rearRead hint D q (Ordinary2754.cap q) l m big n s i := by
  rw [rearTwo q l m big hl, RetainDemand2752.rearRead_eq _ _ _ _ _ _ _ _ _ _ hq hd hm hn hs hi]

theorem packedFour (hint : Fin 4 → WarmAction2752.Plan) (D q l m : ℕ) (big : Bool)
    (n s i : ℕ) (hq : q ≤ 28) (hd : D ≤ 31) (hl : l ≤ q)
    (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    finalRows4 q l (LightMaskList.maskOf m) big n s i =
      RetainDemand2752.fourRead hint D q (Ordinary2754.cap q) l m big n s i := by
  rw [rearFour q l m big hl, RetainDemand2752.fourRead_eq _ _ _ _ _ _ _ _ _ _ hq hd hn hs hi]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
