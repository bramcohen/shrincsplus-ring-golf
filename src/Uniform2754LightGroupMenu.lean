import Uniform2754LightTerminalThree

/-! UNTESTED. Pay a group-dependent terminal limit once. All four
occupancy bases use S, so occupied and unused positions cost the same.
Only the two nonzero groups at load three need a price field. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 1800000

def groupPrice (v : ℕ) := (v * 2^20 + 3999) / 4000

def groupMenu (limit : ℕ → ℕ) : Menu :=
  fun g j => if j < 4 then S else groupPrice (limit g)

theorem groupMenu_price (limit : ℕ → ℕ) (q : ℕ) (h : Bool) (w : Window)
    (hw : domain q w) :
    P q (groupMenu limit) h true w = groupPrice (limit (groupOf h w.k)) * S^q := by
  have size : w.k+w.x+w.y+w.z ≤ q := hw.1
  have hit : ¬ 4 + 16*w.tx + 4*w.ty + w.tz < 4 := by omega
  have power : w.k+(w.x+(w.y+(w.z+(q-w.k-w.x-w.y-w.z)))) = q := by omega
  simp only [P, groupMenu, if_neg hit, if_pos (show (0:ℕ) < 4 by decide),
    if_pos (show (1:ℕ) < 4 by decide), if_pos (show (2:ℕ) < 4 by decide),
    if_pos (show (3:ℕ) < 4 by decide), mul_assoc]
  simp only [← pow_add, power]

theorem terminalPrice_of_groups (q : ℕ) (L : Bool → Window → ℕ) (limit : ℕ → ℕ)
    (bound : ∀ h w, domain q w → L h w ≤ limit (groupOf h w.k)) :
    TerminalPrice q (groupMenu limit) L := by
  intro h w hw
  rw [groupMenu_price limit q h w hw]
  have round (v : ℕ) : v * 2^20 ≤ 4000 * groupPrice v := by
    unfold groupPrice
    norm_num <;> omega
  have pay := (Nat.mul_le_mul_right (2^20) (bound h w hw)).trans (round _)
  calc
    L h w * H q = L h w * 2^20 * (2^144 * S^q) := by unfold H; ring
    _ ≤ 4000 * groupPrice (limit (groupOf h w.k)) * (2^144 * S^q) :=
      Nat.mul_le_mul_right _ pay
    _ = 4000 * 2^144 * (groupPrice (limit (groupOf h w.k)) * S^q) := by ring

theorem terminalPrice_three_grouped : TerminalPrice 3 (groupMenu Lcap) Lthree := by
  apply terminalPrice_of_groups
  intro h w _
  cases h
  · have same : Lcap w.k = Lcap (min w.k 2) := by
      unfold Lcap
      split_ifs <;> omega
    exact le_of_eq (by simpa [Lthree, groupOf, Bool.toNat] using same)
  · simp [Lthree]

#print axioms groupMenu_price
#print axioms terminalPrice_three_grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
