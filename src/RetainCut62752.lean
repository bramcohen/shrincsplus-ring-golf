import RetainCut2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open RetainPacked2752 (pop dueWord)
open RetainPacked2752.Low (bottom)
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 65536

private def clearsAt (b : Fin 2) (d : Fin 4) :=
  ∀ (m : Fin 16) (inc big : Bool), m.val.testBit d.val = true →
    bottom ((tables 6).front d m.val (pop (dueWord inc d m.val)) b.val big) = true

private theorem cut00 : clearsAt 0 0 := by
  unfold clearsAt
  decide +kernel
private theorem cut01 : clearsAt 0 1 := by
  unfold clearsAt
  decide +kernel
private theorem cut02 : clearsAt 0 2 := by
  unfold clearsAt
  decide +kernel
private theorem cut03 : clearsAt 0 3 := by
  unfold clearsAt
  decide +kernel
private theorem cut10 : clearsAt 1 0 := by
  unfold clearsAt
  decide +kernel
private theorem cut11 : clearsAt 1 1 := by
  unfold clearsAt
  decide +kernel
private theorem cut12 : clearsAt 1 2 := by
  unfold clearsAt
  decide +kernel
private theorem cut13 : clearsAt 1 3 := by
  unfold clearsAt
  decide +kernel

theorem clears6 : RetainPacked2752.Cut.Clears (tables 6) := by
  intro b d
  have hb : b = 0 ∨ b = 1 := by omega
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hb with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl
  · exact cut00
  · exact cut01
  · exact cut02
  · exact cut03
  · exact cut10
  · exact cut11
  · exact cut12
  · exact cut13

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
