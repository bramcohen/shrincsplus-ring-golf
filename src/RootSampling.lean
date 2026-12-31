import RootSamplingGate
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2500
variable {S : Type}
structure Plan (S : Type) where
 carry : S → Location → Residue
 keep : S → Location → Bool
 next : S → Digest → S
section
variable {A D L X : Type} (e : A ↪ D) (label : A ≃ L × X) (test : L → Bool)
def decideAt (d : D) : Option A :=
 if h : ∃ a, e a = d then
  if test (label h.choose).1 then some h.choose else none
 else none
end
namespace Arbitrary
variable {A D L X : Type} (e : S → A ↪ D) (label : A ≃ L × X)
 (test : S → L → Bool) (advance : S → D → S)
variable [Fintype X]
variable [Fintype A] [Fintype D] [Fintype L] [Nonempty A] [Nonempty D] [Nonempty L] [Nonempty X]
end Arbitrary
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
variable {S : Type} (p : Plan S) (commit : S → Location → S) (fuel : ℕ)
namespace Arbitrary
variable {A D L X : Type} (e : S → A ↪ D) (label : A ≃ L × X)
 (test : S → L → Bool) (advance : S → D → S)
end Arbitrary
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode Ledger Windows
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 500000
variable {S : Type}
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
