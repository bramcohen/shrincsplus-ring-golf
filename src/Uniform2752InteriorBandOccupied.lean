import Uniform2752InteriorBandWaveCoverage
import Uniform2752InteriorBandLoss

/-! Physical occupied-grid input for the ordinary polynomial. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset Sieve.Later.Grid
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem occupied_coverage {q z u d : ℕ} (p : Tapes (Fin q)) (w : Path) (uu : Fin q → ℕ → ℕ)
    (v : ℕ → ℕ) (t : ℕ) (ht : t < 36) (ok : Valid p w uu v t) (un : Unres p w uu v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) (vz : Wave.valid q z)
    (book : Wave.Cyclic.Book q z u d) :
    (Wave.coverage q z u d).getD t 0 ≤
      ((Sieve.Later.Grid.occupied f p t).biUnion Sieve.Later.Grid.segment).card :=
  covered_cells p w uu v t ht ok un nD nO f hf vz book _ (Sieve.Later.Grid.loss f p t)

#print axioms occupied_coverage
end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover
