import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData2 : List (List (List Nat)) := eval% rapidPanelData 2
def panel2 : Nat → Nat → List Nat := panelLookup panelData2
theorem panel2_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 2 p D y γ (panel2 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 2 panelData2 (by decide +kernel)
#print axioms panel2_ok
end RadiusMini.Mixed
