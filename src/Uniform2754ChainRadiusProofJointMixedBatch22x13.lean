import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData13 : List (List (List Nat)) := eval% rapidPanelData 13
def panel13 : Nat → Nat → List Nat := panelLookup panelData13
theorem panel13_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 13 p D y γ (panel13 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 13 panelData13 (by decide +kernel)
#print axioms panel13_ok
end RadiusMini.Mixed
