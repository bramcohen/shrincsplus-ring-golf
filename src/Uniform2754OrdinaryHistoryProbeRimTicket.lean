import Uniform2754OrdinaryHistoryProbeRimRead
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

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)

abbrev Key := Message × Finset Probe
def ticket (w : Path) (D : Finset Probe) : Key :=
  (compile w (decode D) 36 8 (fun _ => 0), final D)
def continuation (w : Path) (e : Key) :=
  12 - (readOut v ranks w e.2 e.1.last 36 e.1.program + e.1.count)
def silent (w : Path) (e : Key) :=
  survive ranks Seam.Tree.full w c j (tags e.2 36 e.1.program)

theorem silentEq (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S) :
    survive ranks S w c j R = silent ranks c j w (ticket w R) := by
  rw [surviveEq ranks c j need sub,silent,ticket]
  have h := allMasks (decode R) 36 8 (endOnly R)
  rw [recovered need sub] at h
  rw [h,tagEq]

theorem continued (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S) :
    directMargin v ranks S w R = continuation v ranks w (ticket w R) := by
  have k := compiled (t:=36) (n:=8) v ranks w need (decode R) (final R)
    (endOnly R) (fun _ => 0) ((onlyMembers R 36 8).trans sub)
  exact congrArg (fun z : ℚ => 12-z) k

def value (w : Path) (k : ℕ) (e : Key) :=
  silent ranks c j w e * continuation v ranks w e ^ k

theorem evaluated (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    swept v ranks c j S w k = ∑ D ∈ S.powerset,(-1:ℚ)^D.card *
      value v ranks c j w k (ticket w D) := by
  apply sum_congr rfl
  intro D h
  rw [silentEq ranks c j w need (mem_powerset.mp h),
    continued v ranks w need (mem_powerset.mp h),value,mul_left_comm]
#print axioms evaluated
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
