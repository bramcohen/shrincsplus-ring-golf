import Uniform2754HighSourceOrderedEventOrdForestNormal
import Uniform2754HighSourceOrderedEventOrdForestBearing
import Uniform2754HighSourceOrderedEventOrdPinBudget

/-! Locate the day-eleven pair on both schedules and bound the direct edge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

def pairOffset : Z := if b 10 then 1023 else 1024
def directOffset : Z := if b 10 then 2047 else 2048

theorem direct_le : Forest.eF param b 11 (directOffset h) ≤ (1438/100000 : ℝ) := by
  apply (e_bounds h (t := 11) (by decide) (by decide) (directOffset h)).2.trans
  rw [div_le_div_iff₀ (den_pos h _ _) (by norm_num)]
  have hq : (rows h).num 11 (directOffset h).val * 100000 ≤
      1438 * (rows h).den 11 (directOffset h).val := by
    cases h <;> decide +kernel
  exact_mod_cast hq

variable (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

def pairSite : Site := Classical.choose (off_surj path 11 (pairOffset h))

theorem pair_off : off path 11 (pairSite h path) = pairOffset h :=
  Classical.choose_spec (off_surj path 11 (pairOffset h))

theorem direct_off : off path 11 (sh (pairSite h path)) = directOffset h := by
  have hh : off path 11 (sh (pairSite h path)) = off path 11 (pairSite h path) + 1024 := by
    unfold off
    rw [sh_zc]
    ring
  rw [hh,pair_off]
  cases h <;> decide +kernel

include hp in
theorem pair_geometry :
    pairSite h path ∉ R 11 ∧ sh (pairSite h path) ∉ R 11 ∧
    pairSite h path ∉ kids (R 10) ∧ sh (pairSite h path) ∈ kids (R 10) := by
  have hr : R 10 = {rt path b (10-1)} := if_pos (by decide)
  rw [mem_full path b hp (t:=11) (by decide) (by decide),
    mem_full path b hp (t:=11) (by decide) (by decide),hr,PinFlow.two_kids]
  simp only [mem_insert,mem_singleton,← (off_inj path 11).eq_iff,
    off_step path b hp 10,off_rt path b hp (t:=10) (by decide),pair_off,direct_off]
  cases h <;> decide +kernel

include hp in
theorem pair_bearing : e 10 (sh (pairSite h path)) ≤ (1438/100000 : ℝ) := by
  rw [bearing_eq param path b hp (s:=10) (by decide),direct_off]
  exact direct_le h

#print axioms direct_le
#print axioms pair_geometry
#print axioms pair_bearing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
