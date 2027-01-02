import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData1 : List (List (List Nat)) := eval% rapidPanelData 1
def panel1 : Nat → Nat → List Nat := panelLookup panelData1
theorem panel1_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 1 p D y γ (panel1 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 1 panelData1 (by decide +kernel)
#print axioms panel1_ok
end RadiusMini.Mixed
