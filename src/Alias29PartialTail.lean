import Alias29PartialPhysical
import Alias29PartialStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]
def beyond (b : Fin 11) (d : Fin 4) (w : Path) (a : H → Path) (r : Ranks H)
    (c : H → Column) (x : Column) :=
  let i := 4*b.val+d.val
  let y := completePath w x
  let v := fun j => completePath (a j) (c j)
  let p := paths v
  Contacts.Joined p (45-i) (i+1) (Sibling y i) ∧ ¬Visited p (i+1) (Sibling y i) ∧ ¬Immediate p y i ∧
    (∀ j, 4*(b.val+1) ≤ j → j<44 →
      Contacts.Joined p (45-j) (j+1) (Sibling y j) ∨ Paired.covered y v r j) ∧
    Guard (fun j => realize ((a j).site 44) (c j)) (realize (w.site 44) x)
def later (b : Fin 11) (d : Fin 4) (w : Path) (a : H → Path) (r : Ranks H) :=
  avg (fun c => avg (fun x => Masks.ind (beyond b d w a r c x)))
def tail (b : Fin 11) (d : Fin 4) (w : Path) : Cut.Tail H :=
  fun incoming a r => if partialNeed b d incoming w a r then later b d w a r else 0
theorem laterPos (b : Fin 11) (d : Fin 4) (w : Path) (a : H → Path) (r : Ranks H) :
    0 ≤ later b d w a r :=
  div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (Nat.cast_nonneg _)
theorem laterSame (b : Fin 11) (d : Fin 4) (w : Path) (a : H → Path) (r : Ranks H)
    (i : Fin 11) (hi : i.val≤b.val) (z : Row H i) :
    later b d w a (put i z r) = later b d w a r := by
  unfold later
  apply congrArg avg
  funext c
  apply congrArg avg
  funext x
  unfold beyond
  dsimp only
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
  exact forall_congr' fun j => forall_congr' fun l => forall_congr' fun h =>
    or_congr Iff.rfl (unchanged _ _ i z r j (by omega) h)
theorem residual (b : Fin 11) (d : Fin 4) (w : Path) :
    Cut.Residual b.val (tail (H:=H) b d w)
      (fun incoming => charge b d w incoming (fun a => avg (later b d w a))) where
  positive _ a r := by unfold tail;split;exact laterPos ..;exact le_rfl
  unchanged i hi incoming a z r := by
    have e : partialNeed b d incoming w a (put i z r) ↔ partialNeed b d incoming w a r := by
      refine and_congr Iff.rfl (and_congr ?_ (not_congr (unchanged _ _ _ _ _ _ (by omega) (by omega))))
      exact forall_congr' fun j => forall_congr' fun l => forall_congr' fun h =>
        or_congr (unchanged _ _ i z r j (by omega) (by omega)) Iff.rfl
    simp only [tail,e,laterSame b d w a r i hi.le z]
  bound incoming a := partialRank b d w incoming a _ _ (later b d w a)
    (laterPos b d w a) le_rfl (fun z r => by simp only [tail,laterSame b d w a r b le_rfl z,le_refl])
#print axioms residual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
