import Alias29PinAllRows
import Alias29PinAllPass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 9600
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
    {x : H → X × Column} {r : H → Run} {R : Ranks H} {b : Column} {l : Rows H}
def Whole.possible (t : Whole H) (w : Path) (R : Ranks H) (g : H → Status) :=
  t.fits g ∧ t.team.card ≤ 4 ∧ (∀ j, mature (g j) (t.run j) (t.marks j)) ∧
  ∃ (l : Rows H) (f : Slot l ↪ H), pattern l ∈ layouts (counts l) ∧
    (∀ i, counts l i=0 ↔ paid8 t.run R i) ∧ t.marks=labels f (stamped w l) ∧
    ∑ i, counts l i ≤ Fintype.card H
theorem wholePick (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l)
    (q : Guard (fun j => realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b)) :
    ∃ t : Whole H, t.possible w R g ∧ x ∈ t.winning p w S b := by
  choose run runs using fun j => classify8 (p (x j).1) w
  obtain ⟨s,u,h,f⟩ := fourGuard q
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  refine ⟨t,⟨good,u,fun j => (z j).2.1,l,indexed l e.keys,e.layout.1,
    paidLayout runs e,rfl,e.bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
  intro j
  rw [Whole.space]
  split
  · rename_i v
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
  exact (z j).2.2.1
#print axioms wholePick
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
