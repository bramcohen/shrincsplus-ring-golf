import Uniform2754HighSourceOrderedEventOrdPinBandChecks
import Uniform2754HighSourceOrderedEventOrdPinBandProof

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

namespace Band

include hp in
theorem inputs {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 45) (z : Site) :
    let i := (off path t z).val
    e (t-1) z ≤ value ((data h).E t i) ∧
    rawSolo R e (t,z) ≤ value ((data h).U t i) := by
  refine ⟨?_,solo_le h path hp (data h) (checked h) lo hi z⟩
  obtain _|s := t
  · omega
  rw [Nat.add_sub_cancel,bearing_eq param path b hp hi]
  exact edge_le h (data h) (checked h) lo hi _

#print axioms inputs
end Band
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
