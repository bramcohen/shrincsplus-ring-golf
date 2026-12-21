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

/-- The terminal table shortens only the intercepts. Both tables
of an earlier stage retain all 256 bits of every coefficient. -/
def terminalMenuCheck (p : Menu) (data : ℕ → ℕ) : Bool :=
  (List.range 6).all fun g => (List.range 68).all fun j =>
    menuField data g j == (if j < 4 then p g j else p g j / 2^68)

def pairedMenuCheck (q : ℕ) (p next : Menu) (data : ℕ → ℕ) : Bool :=
  (List.range 6).all fun g => (List.range 68).all fun j =>
    (data (48*(q+1)+g) / 2^(256*j) % 2^256 == p g j) &&
    (data (48*(q+1)+6+g) / 2^(256*j) % 2^256 == next g j)

theorem terminalMenuCheck_iff (p : Menu) (data : ℕ → ℕ) :
    terminalMenuCheck p data = true ↔ Menu7 p data := by
  simp only [terminalMenuCheck, menuField, List.all_eq_true, List.mem_range, beq_iff_eq, Menu7]

theorem pairedMenuCheck_iff (q : ℕ) (p next : Menu) (data : ℕ → ℕ) :
    pairedMenuCheck q p next data = true ↔ MenuPair q p next data := by
  simp only [pairedMenuCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    MenuPair]

#print axioms terminalMenuCheck_iff
#print axioms pairedMenuCheck_iff

/-- Check all fields of one terminal word. Its address and the three
fixed slope powers are independent of z and its tag. -/
def terminalRowCheck (q : ℕ) (data : ℕ → ℕ) (h : Bool) (k x y tx ty : ℕ) : Bool :=
  let row := data (addr q h ⟨k, x, y, 0, tx, ty, 0⟩)
  let a := menuField data (groupOf h k)
  let base := a 0 ^ k * a 1 ^ x * a 2 ^ y
  (List.range (q-k-x-y+1)).all fun z =>
    let slopes := base * a 3 ^ z
    (List.range (if z = 0 then 1 else 4)).all fun tz =>
      decide (row / 2^(192*(4*z-3+tz)) % 2^192 * S^(k+x+y+z) ≤
        4000 * 2^48 * (a (4+16*tx+4*ty+tz) * slopes))

theorem terminal_row_read (q : ℕ) (data : ℕ → ℕ) (h : Bool) (w : Window)
    (hw : domain q w)
    (check : terminalRowCheck q data h w.k w.x w.y w.tx w.ty = true) :
    L7 q data h w * S^(w.k+w.x+w.y+w.z) ≤ 4000 * 2^48 * storedPrice data h w := by
  have size : w.k+w.x+w.y+w.z ≤ q := hw.1
  have tz : w.tz < 4 := hw.2.2.2.1
  have hz : w.z = 0 → w.tz = 0 := hw.2.2.2.2.2.2
  simp only [terminalRowCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at check
  have hit := check w.z (by omega) w.tz (by split <;> omega)
  simpa only [L7, addr, storedPrice, Nat.mul_assoc] using hit

#print axioms terminal_row_read

/-- One occupancy slice. Empty populations use only tag zero. -/
def terminalSlice (q : ℕ) (data : ℕ → ℕ) (k : ℕ) : Bool :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (if x = 0 then 1 else 4)).all fun tx =>
        (List.range (if y = 0 then 1 else 4)).all fun ty =>
          terminalRowCheck q data false k x y tx ty &&
          terminalRowCheck q data true k x y tx ty

theorem terminal_of_slices (q : ℕ) (p : Menu) (data : ℕ → ℕ)
    (menu : terminalMenuCheck p data = true)
    (slices : ∀ k ≤ q, terminalSlice q data k = true) :
    TerminalPrice q p (L7 q data) := by
  apply terminal_of_stored q p data ((terminalMenuCheck_iff p data).mp menu)
  intro h w hw
  apply terminal_row_read q data h w hw
  obtain ⟨size, tx, ty, _, hx, hy, _⟩ := hw
  change w.k+w.x+w.y+w.z ≤ q at size
  have check := slices w.k (by omega)
  simp only [terminalSlice, List.all_eq_true, List.mem_range, Bool.and_eq_true] at check
  have pair := check w.x (by omega) w.y (by omega)
    w.tx (by split <;> omega) w.ty (by split <;> omega)
  cases h
  · exact pair.1
  · exact pair.2

#print axioms terminal_of_slices

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
