import Alias29PinAllMenu
import Mathlib.Algebra.MonoidAlgebra.Defs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
abbrev Pick8 := Bool × Run × Bool
def legal8 (g : Status) (z : Pick8) :=
  z.2.1.valid8 ∧ (z.2.1.atSlot 0).central=g.live ∧
  (z.1=true → g.live=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
  (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true))
def choices8 (g : Status) :=
  (univ ×ˢ (runList8 ×ˢ univ)).filter (legal8 g)
def detail8 (k : Bundle8 H) (j : H) : Pick8 :=
  (decide (j ∈ k.1),k.2.1 j,decide (j ∈ k.2.2))
def fold8 (f : H → Pick8) : Bundle8 H :=
  (univ.filter fun j => (f j).1,fun j => (f j).2.1,univ.filter fun j => (f j).2.2)
@[simp] theorem detailFold (f : H → Pick8) : detail8 (fold8 f)=f := by
  funext j
  simp [detail8,fold8]
@[simp] theorem foldDetail (k : Bundle8 H) : fold8 (detail8 k)=k := by
  simp [fold8,detail8]
theorem ledgerEq (g : H → Status) (k : Bundle8 H) :
    k ∈ ledger8 g ↔ detail8 k ∈ Fintype.piFinset (fun j => choices8 (g j)) ∧ k.2.2.card ≤ 4 := by
  simp only [ledger8,mem_filter,mem_product,mem_univ,true_and,and_true,Fintype.mem_piFinset,
    choices8,allowed8,legal8,detail8,decide_eq_true_eq]
  grind
#print axioms ledgerEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
