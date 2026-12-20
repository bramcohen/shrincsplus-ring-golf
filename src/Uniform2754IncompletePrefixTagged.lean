import Uniform2754IncompletePrefixOutline
import Uniform2754IncompletePrefixFollow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def tagged (o : Outline) : List (Spot × ℕ) := o.pattern.route.zip o.pattern.order

def tag (ys : List (Fin q)) (m : Cover.Mark (Fin q)) : Spot × ℕ :=
  ((m.i,m.x),ys.idxOf m.key)

theorem zipTags (ys : List (Fin q)) (xs : OrbitLimits.Demand q) :
    (xs.map Cover.forget).zip ((xs.map Cover.Mark.key).map (fun i => ys.idxOf i)) =
      xs.map (tag ys) := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,ih]
    rfl

theorem taggedEq (d : ↥(catalog j k L q)) :
    tagged (outline (plan d)) = d.val.marks.map (tag (plain d).old) :=
  zipTags _ _

#print axioms taggedEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
