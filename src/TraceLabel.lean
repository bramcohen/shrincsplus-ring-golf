import TraceGeometry
import TraceEvent
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge taps echo lowPos pos Rank.endpoint trace profile event wire
abbrev Record (x : Phys) := Set.range (trace x)
def token (x : Phys) (v : Path) : Record x := ⟨trace x v,v,rfl⟩
def source {x : Phys} (r : Record x) : Path := Classical.choose r.property
theorem reproduces {x : Phys} (r : Record x) : trace x (source r) = r.val :=
 Classical.choose_spec r.property
@[instance_reducible] def records (x : Phys) : Fintype (Record x) :=
  Fintype.ofSurjective (token x) (fun r => ⟨source r,Subtype.ext (reproduces r)⟩)
attribute [local instance] records
variable (i : Fin 31) (x : Phys)
abbrev Witness := Fin (load i) → Record x
def describe (B : Fin (load i) → Path) : Witness i x := fun j => token x (B j)
def replay (w : Witness i x) := fun j => source (w j)
variable (last : ℕ → Curve)
end
end Short2755.Primary.Trio.Track
