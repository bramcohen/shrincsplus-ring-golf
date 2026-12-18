import Uniform2754HighSourceMove
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
def orbit (H : Box n) : Boxes n := univ.image (fun σ : Equiv.Perm (Fin n) => H ∘ σ)

theorem orbitSelf (H : Box n) : H ∈ orbit H :=
  mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩

theorem orbitEq (H G : Box n) (e : G ∈ orbit H) : orbit G=orbit H := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp e
  ext J
  constructor
  · intro a
    obtain ⟨τ,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨τ.trans σ,mem_univ _,rfl⟩
  intro a
  obtain ⟨τ,_,rfl⟩ := mem_image.mp a
  exact mem_image.mpr ⟨τ.trans σ.symm,mem_univ _,by funext j;simp⟩

def representative (s : Boxes n) : Box n :=
  if h : s.Nonempty then h.choose else fun _ _ => False

theorem representativeCost (H : Box n) :
    tailCost (suffix k n x i) (representative (orbit H)) = tailCost (suffix k n x i) H := by
  have h : (orbit H).Nonempty := ⟨H,orbitSelf H⟩
  have u : representative (orbit H) ∈ orbit H := by
    rw [representative,dif_pos h]
    exact h.choose_spec
  obtain ⟨σ,_,w⟩ := mem_image.mp u
  rw [←w,moveCost]

def orbitPrice (s : Boxes n) :=
  ∑ o ∈ s.image orbit, ((s.filter (fun H => orbit H=o)).card : ℚ) *
    tailCost (suffix k n x i) (representative o)

theorem collectOrbits (s : Boxes n) :
    (∑ H ∈ s, tailCost (suffix k n x i) H) = orbitPrice k x i s := by
  have m (H : Box n) (u : H ∈ s) : orbit H ∈ s.image orbit := mem_image_of_mem _ u
  rw [←sum_fiberwise_of_maps_to m,orbitPrice]
  apply sum_congr rfl
  intro o _
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro H a
  rw [←(mem_filter.mp a).2,representativeCost]

theorem groupedRoles (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) :
    priceBoxes (roleRule k x i g hi f).yes = orbitPrice k x i (frontRule k x i g hi f).yes :=
  (splitRoles k x i g hi f).trans (collectOrbits k x i _)
#print axioms groupedRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
