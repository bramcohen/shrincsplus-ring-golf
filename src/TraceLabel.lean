import TraceDirect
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
def occurs (w : Witness i x) (j : Fin (load i)) : Event := event x (w j).val

theorem covered (B : Fin (load i) → Path) :
    ∀ j, wire (B j) ∈ (occurs i x (describe i x B) j).paths :=
  fun j => markedEvent x (B j)

theorem preserved (hi : layer i = 0) (B : Fin (load i) → Path) :
    pick i B x = pick i (replay i x (describe i x B)) x ∧
    occupancy i B (dest i x) = occupancy i (replay i x (describe i x B)) (dest i x) := by
  have a : same x B (replay i x (describe i x B)) :=
    fun j => (reproduces (token x (B j))).symm
  exact ⟨picks hi a, occupancyEq hi a⟩

variable (last : ℕ → Curve)
def value (B : Fin (load i) → Path) :=
  avg (pick i B x) (last (occupancy i B (dest i x))) slots 0

def price (w : Witness i x) := max 0 (value i x last (replay i x w))

theorem realized (hi : layer i = 0) (B : Fin (load i) → Path) :
    value i x last B = value i x last (replay i x (describe i x B)) := by
  obtain ⟨a,b⟩ := preserved i x hi B
  unfold value
  rw [a,b]

theorem positiveCover (hi : layer i = 0) (B : Fin (load i) → Path)
    (h : 0 < value i x last B) :
    ∃ w : Witness i x, value i x last B = price i x last w ∧
      ∀ j, wire (B j) ∈ (occurs i x w j).paths := by
  refine ⟨describe i x B,?_,covered i x B⟩
  unfold price
  rw [←realized i x last hi B,max_eq_right h.le]

#print axioms positiveCover
end
end Short2755.Primary.Trio.Track
