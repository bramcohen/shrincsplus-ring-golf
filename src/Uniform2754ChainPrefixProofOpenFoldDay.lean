import Uniform2754ChainPrefixProofOpenDay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}
def includesDay (n g : ℕ) (y : ℤ) (L : Finset Boundary) :=
  (∀ u ∈ L, u.y=y) ∧
  ∀ a b : List Tile, (Walk.front y).Trail (g-1) y (-1) 0 a →
    (Walk.back y g).Trail g (2048-y-g) (-1) 0 b →
    a.length+b.length ≤ n+2 →
    ∀ s ⊆ (a++b).toFinset, Boundary.mk y a.length (a++b) s ∈ L

theorem foldDay (n : ℕ) (pg : 0 < g) (ly : 0 ≤ y) (ry : y+g ≤ 2048)
    {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (l : Admits (Walk.front y) S (g-1) y (wholeTile g p) A)
    (r : Admits (Walk.back y g) T g (2048-y-g) (wholeTile g p) B) :
    ∃ L, includesDay n g y L ∧ (∑ u ∈ L, sectionWeight g p u) ≤ A (-1) 0 * B (-1) 0 := by
  obtain ⟨X,hx,lx⟩ := Walk.count l (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) ly
  obtain ⟨Y,hy,hY⟩ := Walk.count r (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) (by omega)
  refine ⟨dayMenu y X Y,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨z,_,e⟩ := mem_biUnion.mp hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp e
    rfl
  · intro a b ha hb hl s sub
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr
      ⟨(hx a).mpr ⟨ha,by omega⟩,(hy b).mpr ⟨hb,by omega⟩⟩,?_⟩
    exact mem_image.mpr ⟨s,mem_powerset.mpr sub,rfl⟩
  rw [dayCost _ _ _ _ _ (fun a ha b hb =>
    Walk.clean (by omega : 0 < (g:ℤ)) ((hx a).mp ha).1 ((hy b).mp hb).1)]
  exact mul_le_mul lx hY (sum_nonneg fun b hb => walkNN r ((hy b).mp hb).1)
    (l.nonneg _ _ (by omega) (by omega) (by omega) ly)
#print axioms foldDay
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
