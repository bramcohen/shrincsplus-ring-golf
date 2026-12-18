import Uniform2754OrdinaryHistoryProbeRimCompute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFinalCheckProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def centerCount (w : Path) (e : Key) : ℚ :=
  ∑ d : Draw J,(v d.2/1020)*
    ((∑ t ∈ Icc 36 44,if allowed ranks w e d t then 2^(43-t) else 0 : ℕ) : ℚ)

def measure (w : Path) (e : Key) :=
  compute v ranks w e.2 e.1.last 36 e.1.program + e.1.count

def localValue (r : ℚ) (w : Path) (n k : ℕ) (e : Key) :=
  centerCount v ranks w e ^ n * (1-r*measure v ranks w e)^k

theorem ticketValue (r : ℚ) (w : Path) (n k : ℕ) (D : Finset Probe) :
    meanRate v ranks r w n k (ticket w D) =
      localValue v ranks r w n k (ticket w D) := by
  have h : mean v ranks w (ticket w D) = centerCount v ranks w (ticket w D) := by
    simp only [meanEq,quietCount,centerCount]
  rw [meanRate,localValue,h,measure,continuation]
  have l : 36+(ticket w D).1.program.length=44 := by
    rw [ticket,compiledLength]
  have p : ∀ q ∈ (ticket w D).2,∀ s,future s q := endOnly D
  rw [computeEq v ranks w p _ _ l]
  ring

theorem compact (r : ℚ) (w : Path) (n k : ℕ) (S : Finset Probe) :
    paired w S (meanRate v ranks r w n k) = paired w S (localValue v ranks r w n k) := by
  rw [←pairs,←pairs]
  exact sum_congr rfl fun D _ => congrArg (fun u : ℚ => (-1:ℚ)^D.card * u)
    (ticketValue v ranks r w n k D)
#print axioms compact
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
