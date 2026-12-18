import Uniform2754OrdinaryHistoryProbeRimPhysical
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


def join (a b : Message) : Message :=
  ⟨a.program ++ b.program,b.last,a.count+b.count⟩

theorem concat (w : Path) (X : ℕ → Leaves) (t n m : ℕ) (U : Span) :
    compile w X t (n+m) U =
      join (compile w X t n U) (compile w X (t+n) m (compile w X t n U).last) := by
  induction n generalizing t U with
  | zero => simp [compile,join]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [compile,ih]
    simp only [join,List.cons_append]
    rw [show t+1+n=t+(n+1) by omega]
    congr 1
    omega

theorem same (w : Path) (t n : ℕ) (U : Span)
    (h : ∀ i,t ≤ i → i < t+n → ∀ ys,Probe.later i ys ∈ S ↔ Probe.later i ys ∈ R) :
    compile w (decode S) t n U = compile w (decode R) t n U := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih =>
    have hp : seen S t = seen R t := by
      ext ys
      simp only [seen,mem_filter,h t le_rfl (by omega)]
    have he : decode S t = decode R t := by
      let f := fun z : {d : Finset (List Bool) // d ⊆ Seam.Tree.words (45-t)} =>
        (existsTree z.property).choose
      apply congrArg f (show (⟨seen S t,filter_subset _ _⟩ : {d // d ⊆ Seam.Tree.words (45-t)}) =
        ⟨seen R t,filter_subset _ _⟩ from Subtype.ext hp)
    simp only [compile,he,
      ih (t+1) _ (fun i a b => h i (by omega) (by omega))]
#print axioms concat
#print axioms same
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
