import RetainShiftRear2752
import RetainShiftFront2752
import RetainFrontBridge2752
import RetainRearBridge2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
open PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752 (rearFour)
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift (finalRows4)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem shiftedFrontEntry {r q b m D : ℕ} {big : Bool} {d : Fin 4} {book : ℕ → WarmBanks2752.Book}
    (hq : q ≤ 28)
    (ok : ∀ t ≤ min r (q-b-r), RetainShiftPack2752.check (r+t) q (Ordinary2754.cap q) m
      (q-b) big d D (book t) = true)
    (n i : ℕ) (hn : n ≤ D) (hi : i ≤ n) :
    RetainShiftPack2752.group r q (Ordinary2754.cap q) b m big d D book n i =
      earlyBlock r q d b (LightMaskList.maskOf m) big n i := by
  rw [earlyBlock_eq]
  exact RetainShiftPack2752.group_eq hq ok n i hn hi

theorem fourEntry {q l v D : ℕ} {big : Bool} {p : RetainShiftPack2752.Plans}
    (hq : q ≤ 28) (hl : l ≤ q)
    (ok : RetainShiftPack2752.rearCheck q (Ordinary2754.cap q) l v D big p = true)
    (n s i : ℕ) (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    WarmRead2752.entry (RetainShiftPack2752.box D)
      (RetainShiftPack2752.rearWord q (Ordinary2754.cap q) l v D big p) n s i =
      finalRows4 q l (LightMaskList.maskOf v) big n s i := by
  rw [rearFour q l v big hl]
  exact RetainShiftPack2752.rear_eq hq ok n s i hn hs hi

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
