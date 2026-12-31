import RootGamePositions
import RootDecode
import ByOwner
import RootGate
import Mathlib
import RootJoint
import RootIntegrationDecode
import RootPrefixGeometry
import High
import RootGameCompare
import RootDistinctTape
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
namespace Distinct
structure Layout (J K : Type) [Fintype J] [Fintype K] where
 ν : Law K
 cls : J → Fin 3
 sets : K → Finset J
 mass : K → ℚ
 draws : K → Law J
 live : ∀ k j, j ∈ sets k → (draws k).wt j = rate (mass k) (cls j)
 weights : ∀ k, Zm ≤ mass k ∧ mass k ≤ Z
 counts : ∀ k (t : Fin 3), npos t ≤ Distinct.count cls (sets k) t + missing t ∧
  Distinct.count cls (sets k) t ≤ npos t
end Distinct
end
end Short2755.Primary.RootGame
