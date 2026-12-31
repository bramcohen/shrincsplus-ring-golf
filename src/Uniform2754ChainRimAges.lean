import Uniform2754OrdinaryComputed
import Init
import Uniform2754ChainRimCells
import Uniform2754ChainRimRelease
import Uniform2754OrdinaryHistoryProbePickBandsMatrix
import Uniform2754FinalBalance21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p






end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p





end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p


def five (N a h y l : ℕ) : List Assignment.Block :=
  [⟨h,4/2048,1⟩,⟨a-h,2/2048,1⟩,⟨l,4/2048,0⟩,⟨y-l,2/2048,0⟩,⟨N-a-y,1/2048,0⟩]

section
variable {T : Type} [DecidableEq T]


end
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



def subsetOf (Y : Finset H) : Finset ↥CO := univ.filter fun i => i.val ∈ Y
def freshSix (g : H → Status) := subsetOf (p:=p) (b:=b) (Cohorts.released 6 g)
def flaggedSix (g : H → Status) := subsetOf (p:=p) (b:=b) (Cohorts.marked 6 g)
def old (d : Fin 4) (g : H → Status) :=
  if d.val ≤ 1 then Cohorts.released 5 g ∪ Cohorts.released 4 g else Cohorts.released 5 g
def flagged (d : Fin 4) (g : H → Status) :=
  if d.val ≤ 1 then Cohorts.marked 5 g ∪ Cohorts.marked 4 g else Cohorts.marked 5 g
local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)



def oldBound (d : Fin 4) (five four : ℕ) := if d.val ≤ 1 then five + four else five


end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)






end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}




end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
