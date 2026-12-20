import Uniform2754IncompleteTerminalMonotone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {j : ℕ} {xs : List (Mark (Fin n))} {e : Shape n}

def keysAt (xs : List (Mark (Fin n))) (i : Fin xs.length) := (xs.get i).key

def labels (xs : List (Mark (Fin n))) := univ.image (keysAt xs)

def picked (xs : List (Mark (Fin n))) (u : Finset (Fin n)) :=
  univ.filter fun i => keysAt xs i ∈ u

theorem pickedImage (xs : List (Mark (Fin n))) (u : Finset (Fin n)) :
    (picked xs u).image (keysAt xs) = labels xs ∩ u := by
  ext i
  simp only [picked,labels,mem_image,mem_filter,mem_inter,mem_univ,true_and]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨a,rfl⟩,h⟩
  rintro ⟨⟨a,rfl⟩,h⟩
  exact ⟨a,h,rfl⟩

theorem pickedCard (u : Finset (Fin n)) (lo : 36 ≤ j) (h : repair k r b j xs) :
    picked xs u ∈ univ.powersetCard (labels xs ∩ u).card := by
  apply mem_powersetCard.mpr
  refine ⟨subset_univ _,?_⟩
  rw [←pickedImage]
  exact (card_image_of_injective _ (keyUnique lo h)).symm

theorem variantMem (lo : 36 ≤ B) (hj : B ≤ j) (stop : j < 44)
    (h : repair k r b j xs) (eq : e.1 = readBits r B (46-B))
    (c : ∀ i ∈ labels xs, contact k B r (b i) (e.2 i)) :
    (fun i => e.2 (keysAt xs i)) ∈ variants B e.1 j xs.length (xs.map forget) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have a : tileAt (xs.map forget) i.val = forget (xs.get i) := by simp [tileAt,i.isLt]
  rw [a]
  obtain ⟨l,m,_⟩ := halfSmall h (List.get_mem xs i)
  exact menuMem lo hj (by omega : j+1+(xs.get i).i ≤ 45)
    (c (keysAt xs i) (mem_image_of_mem _ (mem_univ i))) eq m

#print axioms pickedCard
#print axioms variantMem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
