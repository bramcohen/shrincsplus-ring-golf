import Uniform2752InteriorBandSieveExtraGroup

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveExtraGroup (getD_zipWith_max foldl_max_le mxOf_getD)

theorem levels_width (i : ℕ) (s : Tail) :
    (levels i s).length = CUT + 1 - min i CUT := by
  have aux (f k d l a b : ℕ) (fuel : CUT ≤ i+l+f) :
      (levelsLow i k d f l a b).length = CUT - i - l + 1 := by
    induction f generalizing l a b with
    | zero => rw [levelsLow,List.length_singleton]; omega
    | succ f ih =>
      rw [levelsLow]
      split
      · dsimp only
        split
        · rw [List.length_cons,List.length_replicate]
        rw [List.length_cons,ih _ _ _ (by omega)]
        omega
      rw [List.length_singleton]
      omega
  rw [levels,aux _ _ _ _ _ _ (by omega)]
  omega

theorem menu_price {q r i m g j : ℕ} {c : ℤ} {s : Tail}
    {menu : List (ℕ × ℕ × ℤ)} (entry : (m,g,c) ∈ menu)
    (eq : small q r m c g = some s) (range : j < CUT+1-i) :
    (levels i s).getD j 0 ≤ (mxOf q r i menu).getD j 0 := by
  rw [mxOf_getD,if_pos range]
  apply ((foldl_max_le _ _ _).mp le_rfl).2
  exact List.mem_map.mpr ⟨(m,g,c),entry,by simp [terms,eq]⟩

#print axioms menu_price
#print axioms levels_width
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
