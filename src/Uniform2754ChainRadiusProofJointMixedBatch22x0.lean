import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData0 : List (List (List Nat)) := eval% rapidPanelData 0
def panel0 : Nat → Nat → List Nat := panelLookup panelData0
theorem panel0_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 0 p D y γ (panel0 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 0 panelData0 (by decide +kernel)
#print axioms panel0_ok
end RadiusMini.Mixed
