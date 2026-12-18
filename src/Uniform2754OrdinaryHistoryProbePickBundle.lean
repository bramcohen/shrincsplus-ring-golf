import Uniform2754OrdinaryHistoryProbePickDirections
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
def uniformRank (_ : Vector11) : ℚ := 1 / Fintype.card Vector11

def outfits (T : H → Finset X) :=
  Fintype.piFinset fun j => (T j ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
    (univ : Finset Vector11)

def bundleAt (a : H → X) (u : H → Vector11) (c : H → PhysicalRanks.Column) :
    H → Rest X := fun j => ((a j,c j),u j)

theorem uniformAtoms (T : H → Finset X)
    (f : (H → X) → (H → Vector11) → (H → PhysicalRanks.Column) → ℚ) :
    (∑ a ∈ Fintype.piFinset T, Reentry.avg (fun u => Reentry.avg (f a u))) =
      ∑ y ∈ outfits T,(∏ j,uniformRank (y j).2 / 1020) *
        f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2) := by
  let g := fun y : H → Rest X => (∏ j,uniformRank (y j).2 / 1020) *
    f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2)
  let D := (H → X) × (H → Vector11) × (H → PhysicalRanks.Column)
  let z : Finset D := Fintype.piFinset T ×ˢ univ ×ˢ univ
  trans ∑ x ∈ z,g (bundleAt x.1 x.2.1 x.2.2)
  · unfold Reentry.avg
    dsimp only [z]
    rw [sum_product]
    apply sum_congr rfl
    intro a _
    rw [sum_product,sum_div]
    apply sum_congr rfl
    intro u _
    rw [sum_div,sum_div]
    apply sum_congr rfl
    intro c _
    simp only [g,bundleAt,uniformRank,prod_const,card_univ,Fintype.card_fun,
      PhysicalRanks.cardColumn,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    ring
  refine sum_bij (fun x _ => bundleAt x.1 x.2.1 x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [outfits,Fintype.mem_piFinset,bundleAt,mem_product,mem_univ,and_true]
    exact Fintype.mem_piFinset.mp (mem_product.mp hx).1
  · rintro ⟨a,u,c⟩ _ ⟨e,v,b⟩ _ h
    exact Prod.ext (funext fun j => congrArg (fun t : Rest X => t.1.1) (congrFun h j))
      (Prod.ext (funext fun j => congrArg Prod.snd (congrFun h j))
      (funext fun j => congrArg (fun t : Rest X => t.1.2) (congrFun h j)))
  intro y hy
  refine ⟨(fun j => (y j).1.1,fun j => (y j).2,fun j => (y j).1.2),?_,rfl⟩
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
    (mem_product.mp (mem_product.mp (Fintype.mem_piFinset.mp hy j)).1).1,
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩

#print axioms uniformAtoms
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
