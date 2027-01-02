import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1500000
def panelData14 : List (List (List Nat)) := eval% rapidPanelData 14
def panel14 : Nat → Nat → List Nat := panelLookup panelData14
theorem panel14_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 14 p D y γ (panel14 p D)[y*(9-p-D)+γ]! :=
  panel_ok_of_check 14 panelData14 (by decide +kernel)
#print axioms panel14_ok
end RadiusMini.Mixed
