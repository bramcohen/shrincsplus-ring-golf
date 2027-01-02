import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData3 : List (List (List Nat)) := eval% rapidPanelData 3
def panel3 : Nat → Nat → List Nat := panelLookup panelData3
theorem panel3_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 3 p D y γ (panel3 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 3 panelData3 (by decide +kernel)
#print axioms panel3_ok
end RadiusMini.Mixed
