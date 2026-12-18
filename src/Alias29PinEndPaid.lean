import Alias29PinEndLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Finset Paired PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500
variable {H : Type} {a : H → Path} {w : Path} {c : H → Column}
    {r : H → Run} {b : Column} {R : Ranks H} {l : Rows H}
def paid8 (r : H → Run) (R : Ranks H) (i : Fin 8) :=
  let t := 36+i.val
  let d := Paths.ordinary R.2 t
  ∃ j, d < ((r j).atSlot i.val).bid d (stripDigits R.1 j t)
theorem payEvent (a w : Path) (t d k : ℕ) :
    d < (event a w t).bid d k ↔
    a.site (t+1)=Sibling w t ∨ step (a.site t) (!(a.dir t))=Sibling w t ∧ d≤k := by
  rw [event,bidEq,a.follows,Sibling]
  split_ifs <;> simp_all <;> omega
theorem paidCovered (runs : ∀ j, Models8 (a j) w (r j)) (i : Fin 8) :
    paid8 r R i ↔ covered (completePath w b) (fun j => completePath (a j) (c j)) R (36+i.val) := by
  have m (j : H) : (r j).atSlot i.val =
      event (completePath (a j) (c j)) (completePath w b) (36+i.val) :=
    ((runs j).2 _ i.isLt).symm.trans (extSlot _ _ _ _ i.isLt).symm
  simp only [paid8,m,payEvent,exists_or,covered,Direct,Visited,GoodSend,paths]
theorem paidLayout (runs : ∀ j, Models8 (a j) w (r j))
    (e : exactRows (fun j => completePath (a j) (c j)) (completePath w b) R l) :
    ∀ i, counts l i=0 ↔ paid8 r R i :=
  fun i => (e.layout.2 i).trans (paidCovered runs i).symm
#print axioms paidLayout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
