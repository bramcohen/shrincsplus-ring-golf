import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData7 : List (List (List Nat)) := eval% rapidPanelData 7
def panel7 : Nat → Nat → List Nat := panelLookup panelData7
theorem panel7_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 7 p D y γ (panel7 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 7 panelData7 (by decide +kernel)
#print axioms panel7_ok
end RadiusMini.Mixed
