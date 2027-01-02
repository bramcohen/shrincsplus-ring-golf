import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData12 : List (List (List Nat)) := eval% rapidPanelData 12
def panel12 : Nat → Nat → List Nat := panelLookup panelData12
theorem panel12_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 12 p D y γ (panel12 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 12 panelData12 (by decide +kernel)
#print axioms panel12_ok
end RadiusMini.Mixed
