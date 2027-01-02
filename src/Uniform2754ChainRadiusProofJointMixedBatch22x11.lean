import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData11 : List (List (List Nat)) := eval% rapidPanelData 11
def panel11 : Nat → Nat → List Nat := panelLookup panelData11
theorem panel11_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 11 p D y γ (panel11 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 11 panelData11 (by decide +kernel)
#print axioms panel11_ok
end RadiusMini.Mixed
