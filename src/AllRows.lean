import RootPrefixGeometry
import RootJoint
import RootGate
import Mathlib
import RootAssembleLift
import RootFitsModel
import RootFitsLayout
import RootEarlyBind
import RootCountSingle
import RootDecode
import ByOwner
import TrioPath
import RootCountTilt
import RootOfferScan
import RootFitsRetry
import TrioKnots
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000
def rows : List (Row × ℚ) := [(tightG,1),(tightH,1011/1000),(tightI,1035/1000),
 (tightJ,1093/1000),(tightK,1222/1000),(tightL,1464/1000),(tightM,1884/1000),
 (tightN,2425/1000),(tightO,3114/1000)]
theorem coverage (w : Row) (h : w ∈ tightTable) : ∃ r, (w,r) ∈ rows := by
 have hm : w ∈ rows.map Prod.fst := h
 obtain ⟨⟨u,r⟩,hr,e⟩ := List.mem_map.mp hm
 subst w
 exact ⟨r,hr⟩
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000
variable {D J : Type} [Fintype J] [DecidableEq J]
omit [Fintype J] in
attribute [local irreducible] Offer.pick Offer.failed acceptSplit
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]
def prior (ν : Law K) (D : Type) [Fintype D] [Nonempty D] : Law (K × D) :=
 Assemble.extend ν (fun _ => push (id : D → D))
abbrev Draws (w : Row) := Fin (2^40+w.cap) → Fin (2^26) → Digest
abbrev State (K : Type) (w : Row) := K × Draws w
variable (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row)
include o in
omit [Fintype K] in
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000
variable {K I : Type} [Fintype K] [Fintype I]
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
end
end Short2755.Primary.RootGame.AllRows
