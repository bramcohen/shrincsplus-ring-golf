import Uniform2754HighSourceOrderedEventOrdPinBundles
import Uniform2754HighSourceOrderedEventOrdForestMomentBackground

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

def rawCap (t : ℕ) (z : Site) :=
  let j := (off path t z).val
  ((rows h).num t j : ℝ) / (rows h).den t j *
    (if z ∈ kids (R (t-1)) then 1 else scaled ((rows h).carry t j))

include hp in
theorem rawSolo_cap {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (z : Site) :
    0 ≤ rawSolo R e (t,z) ∧ rawSolo R e (t,z) ≤ rawCap h path t z := by
  obtain _|s := t
  · omega
  simp only [rawSolo,rawCap,Nat.add_sub_cancel]
  split
  · rw [mul_one,bearing_eq param path b hp hi]
    exact e_bounds_through h (by omega) hi _
  change 0 ≤ absolute h path (s+1) z ∧ absolute h path (s+1) z ≤ _
  unfold absolute
  rw [background_eq param path b hp hi]
  by_cases he : s+1 ≤ 41
  · rw [Rows.carry,if_pos he]
    exact orphan_bounds h (by omega) he _
  rw [Rows.carry,if_neg he]
  have hle := late_orphan_bounds h (s+1-42) (by omega) (off path (s+1) z)
  rw [show s+1-42+42=s+1 by omega] at hle
  exact hle

#print axioms rawSolo_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
