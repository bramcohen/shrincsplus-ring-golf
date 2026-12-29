import RetainWarmFront2752
import RetainWarmRear2752
import RetainFrontRows2752
import RetainRearBridge2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open WarmBanks2752 (Book)
open WarmSource2752 (checkLeft checkRight leftWord rightWord)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem frontEntry {q m k D : ℕ} {big : Bool} {book : Book} (hq : q ≤ 28)
    (ok : checkLeft (RetainWarmLink2752.input q (Ordinary2754.cap q) big) D book m k = true)
    (n i : ℕ) (hn : n ≤ D) (hi : i ≤ n) :
    WarmRead2752.entry (WarmFront2752.box D)
      (leftWord (RetainWarmLink2752.input q (Ordinary2754.cap q) big) D book m k) n 0 i =
      initialRows q (RetainWarmLink2752.firstSlot m) k (LightMaskList.maskOf m) big n 0 i := by
  rw [WarmSource2752.left_eq (x := RetainWarmLink2752.input q (Ordinary2754.cap q) big) hq ok n i hn hi, RetainWarmLink2752.left_eq _ _ _ _ _ hq,
    unshiftedRows]

theorem rearEntry {q v l D : ℕ} {big : Bool} {book : Book} (hq : q ≤ 28)
    (hv : v < 16) (hl : l ≤ q)
    (ok : checkRight (RetainWarmLink2752.input q (Ordinary2754.cap q) big) D book v l = true)
    (n s i : ℕ) (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    WarmRead2752.entry (WarmRear2752.box D)
      (rightWord (RetainWarmLink2752.input q (Ordinary2754.cap q) big) D book v l) n s i =
      finalRows q l (LightMaskList.maskOf v) big n s i := by
  rw [WarmSource2752.right_eq (x := RetainWarmLink2752.input q (Ordinary2754.cap q) big) hq ok n s i hn hs hi, RetainWarmLink2752.right_eq _ _ _ _ _ hv,
    rearTwo q l v big hl]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
