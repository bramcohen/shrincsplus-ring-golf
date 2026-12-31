import Uniform2754OrdinaryHistoryProbeOwnerFlat
import Uniform2754OrdinaryHistoryProbeOwnerLedger
import Uniform2754OrdinaryHistoryProbeOwnerSplitSum
import Uniform2754OrdinaryHistoryProbePickBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


abbrev Rest (X : Type) := (X × PhysicalRanks.Column) × Vector11
def atoms (a : Fin n → BidRow I p w q) := Fintype.piFinset (fun k => (a k).choices)
def fields (a : Fin n → BidRow I p w q) (i : Fin n → I) :=
  Fintype.piFinset (fun k => ((a k).pool (i k) ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
    (univ : Finset Vector11))

def zipAtoms (i : Fin n → I) (y : Fin n → Rest X) : Fin n → Atom I X := fun k => ⟨i k,y k⟩

theorem splitAtoms (a : Fin n → BidRow I p w q) (g : (Fin n → Atom I X) → ℚ) :
    (∑ y ∈ Fintype.piFinset (fun k => domain (a k)),g y) =
    ∑ i ∈ atoms a,∑ y ∈ fields a i,g (zipAtoms i y) := by
  symm
  trans ∑ t ∈ (atoms a).sigma (fields a),g (zipAtoms t.1 t.2)
  · rw [sum_sigma]
  refine sum_bij (fun t _ => zipAtoms t.1 t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨hi,hy⟩ := mem_sigma.mp ht
    exact Fintype.mem_piFinset.mpr (fun k => mem_sigma.mpr
      ⟨Fintype.mem_piFinset.mp hi k,Fintype.mem_piFinset.mp hy k⟩)
  · rintro ⟨i,y⟩ _ ⟨j,z⟩ _ e
    have u : i=j := funext fun k => congrArg Sigma.fst (congrFun e k)
    have s : y=z := funext fun k =>
      congrArg (fun t : Atom I X => t.2) (congrFun e k)
    rw [u,s]
  intro y hy
  refine ⟨⟨fun k => (y k).1,fun k => (y k).2⟩,?_,rfl⟩
  exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr
    (fun k => (mem_sigma.mp (Fintype.mem_piFinset.mp hy k)).1),
    Fintype.mem_piFinset.mpr (fun k => (mem_sigma.mp (Fintype.mem_piFinset.mp hy k)).2)⟩

#print axioms splitAtoms
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
