import Uniform2752InteriorFoldBookCaps

/-! The 36 coverage entries of EarlyWave, evaluated on a certified
three-word book. At slot 35 reserve two cells for omitted endpoints. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def required (q z u d t : ℕ) :=
  256 - windowK q (bookCaps q z u d) (36 - t) 256 - (if t = 35 then 2 else 0)

def coverage (q z u d : ℕ) := (List.range 36).map (required q z u d)

theorem coverage_size (q z u d : ℕ) : (coverage q z u d).length = 36 := by simp [coverage]

theorem coverage_at (q z u d t : ℕ) (ht : t < 36) :
    (coverage q z u d).getD t 0 = required q z u d t := by
  unfold coverage
  rw [List.getD_eq_getElem _ _ (by simpa using ht),List.getElem_map,List.getElem_range]

end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave

namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem covered_cells {q z u d : ℕ} (p : Tapes (Fin q)) (w : Path) (uu : Fin q → ℕ → ℕ)
    (v : ℕ → ℕ) (t : ℕ) (ht : t < 36) (ok : Valid p w uu v t) (un : Unres p w uu v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) (vz : Wave.valid q z)
    (book : Wave.Cyclic.Book q z u d) (n : ℕ)
    (loss : ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card ≤
      n + (if t = 35 then 2 else 0)) :
    (Wave.coverage q z u d).getD t 0 ≤ n := by
  have h := coverageBook p w uu v t ht.le ok un nD nO f hf vz book
  rw [Wave.coverage_at _ _ _ _ _ ht,Wave.required]
  omega

#print axioms covered_cells
end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover
