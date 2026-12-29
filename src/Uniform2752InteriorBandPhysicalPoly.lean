import Uniform2752InteriorBandOccupied
import Uniform2752InteriorBandActual

/-! At a live unresolved ordinary slot without a direct or outer
visit, the tariff polynomial on the occupied marker sites pays one. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset Sieve.Later Sieve.Columns.Fanout Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem paid_ordinary {q z u d : ℕ} (p : Tapes (Fin q)) (w : Path) (uu : Fin q → ℕ → ℕ)
    (v : ℕ → ℕ) (t : ℕ) (ht : t < 36) (ok : Valid p w uu v t) (un : Unres p w uu v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) (vz : Wave.valid q z)
    (book : Wave.Cyclic.Book q z u d)
    {X : Type} (k : X → Key) (S : Finset X)
    (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (seen : Finset X) (sub : seen ⊆ S) (all : Grid.occupied f p t ⊆ seen.image k)
    (K : Consts) (hu : 0 < K.weight)
    (check : Words.complete K q ((Wave.coverage q z u d).getD t 0) = true) :
    let T := polynomial K q ((Wave.coverage q z u d).getD t 0)
    1 ≤ ∑ m ∈ (family k S T).filter (fun m => m ⊆ seen), coeff K.weight T (shape k m) := by
  apply actual_cover k S validAt inj K q _ hu check seen sub
  refine (occupied_coverage p w uu v t ht ok un nD nO f hf vz book).trans (card_le_card ?_)
  intro y hy
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (all ha)
  exact mem_biUnion.mpr ⟨x,hx,h⟩

#print axioms paid_ordinary
end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover
