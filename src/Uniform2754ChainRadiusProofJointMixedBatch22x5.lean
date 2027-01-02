import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData5 : List (List (List Nat)) := eval% rapidPanelData 5
def panel5 : Nat → Nat → List Nat := panelLookup panelData5
theorem panel5_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 5 p D y γ (panel5 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 5 panelData5 (by decide +kernel)
#print axioms panel5_ok
end RadiusMini.Mixed
