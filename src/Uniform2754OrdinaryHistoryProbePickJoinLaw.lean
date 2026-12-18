import Uniform2754OrdinaryHistoryProbePickOutfits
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


variable {H : Type} [Fintype H] [DecidableEq H]
def localValue (s : SampleIndex) (q : Vector11) (w : Path) (p : X → Path)
    (d : N → Rim.Draw Vector11) (x : N → X) (z : Fin n → Rest X) :=
  if labeled (routed (futureRouting q) s) (fun u => (d u).1) (fun u => (d u).2)
    p (Pool.target (futureTargets w q) s) x (fun k => ((z k).1.1,(z k).1.2,(z k).2)) then (1:ℚ) else 0

theorem localValueEq (s : SampleIndex) (q : Vector11) (w : Path) (p : X → Path)
    (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :
    suffixTarget w q (fun j => p (y j).1.1) s (fun j => (y j).2) (fun j => (y j).1.2) =
    localValue s q w p (onCenter e y) (centerPaths e y) (onOther e y) := by
  let r := routed (futureRouting q) s
  let t := Pool.target (futureTargets w q) s
  let a := fun j => completePath (p (y j).1.1) (y j).1.2
  let c := fun j => (y j).1.2
  let u := fun j => (y j).2
  have h := relabel e.surjective r a c u t
  have lift {Y : Type} (f : H → Y) :
      f ∘ e = Sum.elim (fun i => f (e (.inl i))) (fun j => f (e (.inr j))) := by
    funext i
    cases i <;> rfl
  rw [lift,lift,lift] at h
  unfold suffixTarget localValue Masks.ind
  exact if_congr h.symm rfl rfl

theorem splitMass (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :
    (∏ j,uniformRank (y j).2 / 1020) = Rim.drawMass uniformRank (onCenter e y) *
      (∏ k,uniformRank (onOther e y k).2 / 1020) := by
  rw [←Equiv.prod_comp e (fun j => uniformRank (y j).2 / 1020),Fintype.prod_sum_type]
  rfl

#print axioms localValueEq
#print axioms splitMass
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
