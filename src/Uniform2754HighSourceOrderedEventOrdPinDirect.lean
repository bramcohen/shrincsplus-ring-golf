import Uniform2754HighSourceOrderedEventOrdForestMomentBase
import Uniform2754HighSourceOrderedEventOrdPinRawCap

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

open ForestMoment (row)
open ForestMoment.Input (lam K)
def slack : ℚ := 1000001/1000000
def stepRate (t : ℕ) : ℚ :=
  if ht : 31 ≤ t ∧ t ≤ 45 then
    let i : Fin 15 := ⟨t-31,by omega⟩
    (row i).u / lam i.succ
  else 1438/100000
def stepFactor (t : ℕ) : ℚ :=
  if ht : 31 ≤ t ∧ t ≤ 45 then
    let i : Fin 15 := ⟨t-31,by omega⟩
    (row i).v / K i.succ
  else 1

def invCap (t : ℕ) : ℚ :=
  ((rowWu D 16 29 true t + FuN D (rowWu D 16 29 true) (t+1) : ℕ) : ℚ) / D

theorem run_ticks : ∀ i : Fin 36, 1 ≤ stepFactor (i.val+10) ∧
    slack^2 * invCap (i.val+10) ≤ stepRate (i.val+10) := by decide +kernel

def Rows.direct (a : Rows) (t j : ℕ) : ℚ :=
  let c := a.child (t-1) (a.root (t-1)) j
  ((a.num t c : ℚ) / a.den t c) * ((bRate t : ℚ) / D)

theorem direct_ticks : ∀ h : Bool, ∀ i : Fin 36, ∀ j : Fin 2,
    (rows h).direct (i.val+10) j.val ≤ slack * stepFactor (i.val+10) := by decide +kernel

#print axioms run_ticks
#print axioms direct_ticks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
