import TrioLabels
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
theorem rawBound (p : Phys) : bits (U:=16) p 14 < 2^44 := by
 have h := bitsBound (U:=16) p 14
 rw [(sizes.2.2 16 (by simp)).2.1] at h
 exact h
abbrev Wire := Fin (16*2^44)
def encode (p : Phys) : Wire :=
 ⟨p.1.val*2^44+bits (U:=16) p 14,by have := rawBound p; omega⟩
def underlying (p : Path) : Phys := (⟨p.1.val%16,by omega⟩,p.2)
def wire (p : Path) := encode (underlying p)
end
end Short2755.Primary.Trio.Joint
