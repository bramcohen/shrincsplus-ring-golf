import Uniform2754LightTagRange

/-! UNTESTED. A nonzero tag forces its count to start at one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def tagMin (t : ℕ) := if t = 0 then 0 else 1

theorem tagMin_le (t n : ℕ) : tagMin t ≤ n ↔ (n = 0 → t = 0) := by
  unfold tagMin
  split <;> omega

def tagged (t k x y z : ℕ) : Window := ⟨k,x,y,z,t/16,t/4%4,t%4⟩

theorem tagged_domain (q t k x y z : ℕ) (ht : t < 64) :
    domain q (tagged t k x y z) ↔
      k+x+y+z ≤ q ∧ tagMin (t/16) ≤ x ∧ tagMin (t/4%4) ≤ y ∧ tagMin (t%4) ≤ z := by
  simp only [domain, Reuse.Later.valid, tagged, tagMin_le]
  have a : t/16 < 4 := by omega
  have b : t/4%4 < 4 := by omega
  have c : t%4 < 4 := by omega
  simp only [a, b, c, true_and]

theorem tagged_tag (t k x y z : ℕ) : tag (tagged t k x y z) = 4+t := by
  simp only [tag, tagged]
  omega

theorem tagged_recover (q : ℕ) (w : Window) (hw : domain q w) :
    tagged (tag w-4) w.k w.x w.y w.z = w := by
  obtain ⟨_, hx, hy, hz, _⟩ := hw
  have x : (tag w-4)/16 = w.tx := by unfold tag; omega
  have y : (tag w-4)/4%4 = w.ty := by unfold tag; omega
  have z : (tag w-4)%4 = w.tz := by unfold tag; omega
  unfold tagged
  rw [x, y, z]

#print axioms tagged_domain
#print axioms tagged_recover
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
