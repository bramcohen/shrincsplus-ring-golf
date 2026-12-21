import Uniform2754T2Sources

/-! UNTESTED. Lift the terminal comparison on the stored 128-bit
menu fields to the original, untruncated price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired
noncomputable section
set_option maxHeartbeats 1600000

def menuField (data : ℕ → ℕ) (g j : ℕ) := data g / 2^(128*j) % 2^128

def storedPrice (data : ℕ → ℕ) (h : Bool) (w : Window) :=
  let a := menuField data (groupOf h w.k)
  a (4+16*w.tx+4*w.ty+w.tz) * a 0 ^ w.k * a 1 ^ w.x * a 2 ^ w.y * a 3 ^ w.z

theorem stored_price_le (q : ℕ) (p : Menu) (data : ℕ → ℕ) (hm : Menu7 p data)
    (h : Bool) (w : Window) (hw : domain q w) :
    2^68 * storedPrice data h w * S^(q-w.k-w.x-w.y-w.z) ≤ P q p h true w := by
  let g := groupOf h w.k
  let j := 4+16*w.tx+4*w.ty+w.tz
  have hg : g < 6 := by unfold g groupOf; cases h <;> simp [Bool.toNat] <;> omega
  have hj : j < 68 := by unfold j; unfold domain at hw; omega
  have slope (i : ℕ) (hi : i < 4) : menuField data g i = p g i :=
    (hm g hg i (by omega)).trans (if_pos hi)
  have intercept : 2^68 * menuField data g j ≤ p g j := by
    unfold menuField
    rw [hm g hg j hj, if_neg (by unfold j; omega), Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  unfold P
  apply Nat.mul_le_mul_right
  change 2^68 * (menuField data g j * menuField data g 0 ^ w.k *
    menuField data g 1 ^ w.x * menuField data g 2 ^ w.y * menuField data g 3 ^ w.z) ≤
      p g j * p g 0 ^ w.k * p g 1 ^ w.x * p g 2 ^ w.y * p g 3 ^ w.z
  rw [slope 0 (by decide), slope 1 (by decide), slope 2 (by decide), slope 3 (by decide)]
  simp only [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ intercept)))

#print axioms stored_price_le
/-- After cancelling the common power of S the test uses only the
occupied count. The 48 bits are 68 restored bits minus the 20-bit
difference between the exponents in H and TerminalPrice. -/
theorem terminal_of_stored (q : ℕ) (p : Menu) (data : ℕ → ℕ) (hm : Menu7 p data)
    (check : ∀ h w, domain q w →
      L7 q data h w * S^(w.k+w.x+w.y+w.z) ≤ 4000 * 2^48 * storedPrice data h w) :
    TerminalPrice q p (L7 q data) := by
  intro h w hw
  have size : w.k+w.x+w.y+w.z ≤ q := hw.1
  let r := q-w.k-w.x-w.y-w.z
  have powers : S^q = S^(w.k+w.x+w.y+w.z) * S^r := by
    rw [← pow_add, show w.k+w.x+w.y+w.z+r = q by unfold r; omega]
  calc
    _ = 2^164 * (L7 q data h w * S^(w.k+w.x+w.y+w.z)) * S^r := by
      unfold H
      rw [powers]
      ring
    _ ≤ 2^164 * (4000 * 2^48 * storedPrice data h w) * S^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (check h w hw))
    _ = 4000 * 2^144 * (2^68 * storedPrice data h w * S^r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (stored_price_le q p data hm h w hw)

#print axioms terminal_of_stored

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
