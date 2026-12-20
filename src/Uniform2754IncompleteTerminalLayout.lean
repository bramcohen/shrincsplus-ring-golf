import Uniform2754IncompleteTerminalDecode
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
variable {xs : List (Mark (Fin n))} {j : ℕ} {e : Shape n}

theorem labelsCard (lo : 36 ≤ j) (h : repair k r b j xs) :
    (labels xs).card = xs.length := by
  have inj : Function.Injective (keysAt xs) := keyUnique lo h
  rw [labels,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem layoutExists (lo : 36 ≤ B) (hj : B ≤ j) (stop : j < 44)
    (h : repair k r b j xs) (eq : e.1 = readBits r B (46-B))
    (c : ∀ i ∈ labels xs, contact k B r (b i) (e.2 i)) (u : Finset (Fin n)) :
    ∃ z ∈ layouts B e.1 j xs.length (labels xs) u, Layout.fits z e := by
  have mem (i : Fin xs.length) : keysAt xs i ∈ labels xs :=
    mem_image_of_mem _ (mem_univ _)
  have tag (i : Fin xs.length) : keysAt xs i ∈ u ↔ i ∈ picked xs u := by simp [picked]
  have inj : Function.Injective (keysAt xs) := keyUnique (lo.trans hj) h
  let ord := named (keysAt xs) inj mem tag
  let v := fun i => e.2 (keysAt xs i)
  refine ⟨⟨picked xs u,ord,⟨xs.map forget,v⟩⟩,?_,?_⟩
  · exact mem_sigma.mpr ⟨pickedCard u (lo.trans hj) h,mem_product.mpr
      ⟨mem_univ _,mem_sigma.mpr ⟨planMem lo hj stop h,variantMem lo hj stop h eq c⟩⟩⟩
  have decode : orderedName ord = keysAt xs := namedEq _ _ _ _
  show (∀ i, v i = e.2 (orderedName ord i)) ∧ univ.image (orderedName ord) = labels xs
  rw [decode]
  exact ⟨fun _ => rfl,rfl⟩

#print axioms layoutExists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
