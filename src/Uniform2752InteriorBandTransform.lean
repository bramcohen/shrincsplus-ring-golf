import Uniform2752InteriorBandLineValue
import Uniform2752InteriorBandGroupLine
import Uniform2752InteriorBandLaneBound
import Uniform2752InteriorBandLane
import Uniform2752InteriorBandKept

/-! The actual packed column dominates the entire integer sum
assigned to any nonempty prescription. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Lanes
open Uniform2752InteriorBandPrice (unpackMax)
set_option autoImplicit false

theorem column_bound (K : Consts) (q c : ℕ) (short : Short K q c)
    (len : (polynomial K q c).length =
      (Uniform2752InteriorBandTariff.split K q 3 [] [] c 128).length)
    (j : List ℕ) (pos : 0 < j.length) (cap : j.length ≤ 4)
    (x : List ℕ) (small : ∀ i, x.getD i 0 ≤ K.unit) :
    ((Loop.bucket (keyOf j) (items K q c)).map (charge x)).sum ≤
      unpackMax (column K q c (j.length-1)) x := by
  let g := Loop.bucket (keyOf j) (sorted K q c)
  have p : g.Perm (Loop.bucket (keyOf j) (items K q c)) :=
    (perm K q c).filter _
  rw [← (p.map (charge x)).sum_eq]
  by_cases h : g = []
  · simp [h]
  have inList := in_lines K q c short len j pos cap h
  let l := lines K q c (j.length-1)
  have clean : ∀ t ∈ l, Clean t.2 := by
    intro t ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact line_clean b
  let rows := finish l []
  have all : ∀ r ∈ rows, Clean r := final_clean l [] clean (by simp)
  have now : (line g).2 ∈ l.map Prod.snd := List.mem_map.mpr ⟨_,inList,rfl⟩
  obtain ⟨r,mem,up⟩ := final_row x l [] clean (by simp) (Or.inr now)
  refine (line_value x g).trans (up.trans ?_)
  rw [← row_value x rows mem (all _ mem)]
  exact lane K rows x (fun t ht => fits K.unit rows x small ht (all t ht)) mem

#print axioms column_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
