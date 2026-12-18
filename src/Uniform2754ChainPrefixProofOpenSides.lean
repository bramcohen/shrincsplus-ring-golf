import Uniform2754ChainPrefixProofOpenPrefixes
import Uniform2754ChainPrefixProofOpenFoldDay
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

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}



variable {p : Tile → ℚ} {U : Finset Tile} {F : ℤ → ℤ → ℚ} {N : ℤ}


theorem sectionMenu (w : Forward D U g N p F) (hg : 0 ≤ g)
    (lo : 0 ≤ r) (hi : r ≤ N) :
    ∃ X : Finset (List Tile),
      (∀ xs, xs ∈ X ↔ (D.side r).Trail g r (-1) 0 xs) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F r (r+g) := by
  obtain ⟨X,hX,b⟩ := prefixes w r.toNat r (r+g) lo hi le_rfl
  let test := fun xs => (D.side r).Trail g r (-1) 0 xs
  refine ⟨X.filter test, ?_, (sum_le_sum_of_subset_of_nonneg (filter_subset _ X)
    (fun xs _ _ => walkPos w.nn xs)).trans b⟩
  intro xs
  refine ⟨fun h => (mem_filter.mp h).2,fun t => mem_filter.mpr ⟨?_,t⟩⟩
  have m := strip (D.side r) D id (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1) t
  obtain ⟨a,e⟩ := advance m .start
  simp only [List.map_id,List.nil_append] at e
  exact hX xs ⟨a,e,cut e hg⟩

def productSide (g : ℕ) (F G : ℤ → ℤ → ℚ) (y : ℤ) :=
  F y (y+g-1) * G (2048-y-g) (2048-y)

theorem pairMenu {d : ℕ} (hd : 0 < d) {y : ℤ} (lo : 0 ≤ y) (hi : y+d ≤ 2048)
    {S T : Finset Tile} {A B : ℤ → ℤ → ℚ} {v : ℚ}
    (left : Forward Forest.sides S (d-1) 2047 (wholeTile d v) A)
    (right : Forward (Forest.sides.flip 2048) T d 2047 (wholeTile d v) B) (n : ℕ) :
    ∃ L, includesDay n d y L ∧
      (∑ u ∈ L, sectionWeight d v u) ≤ productSide d A B y := by
  obtain ⟨X,hx,lx⟩ := sectionMenu left (by omega) lo (by omega)
  obtain ⟨Y,hy,ly⟩ := sectionMenu right (r:=2048-y-d) (by omega) (by omega) (by omega)
  refine ⟨dayMenu y X Y,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨z,_,e⟩ := mem_biUnion.mp hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp e
    rfl
  · intro a b ha hb _ s sub
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨(hx a).mpr ha,(hy b).mpr hb⟩,?_⟩
    exact mem_image.mpr ⟨s,mem_powerset.mpr sub,rfl⟩
  rw [dayCost _ _ _ _ _ (fun a ha b hb =>
    Walk.clean (by omega : 0 < (d:ℤ)) ((hx a).mp ha) ((hy b).mp hb))]
  have pos := sum_nonneg (s:=X) fun z _ => walkPos left.nn z
  unfold productSide
  rw [show y + ((d:ℤ)-1)=y+d-1 by omega] at lx
  rw [show 2048-y-(d:ℤ)+d=2048-y by omega] at ly
  exact mul_le_mul lx ly (sum_nonneg fun z _ => walkPos right.nn z) (pos.trans lx)
#print axioms pairMenu
end Arrival
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
