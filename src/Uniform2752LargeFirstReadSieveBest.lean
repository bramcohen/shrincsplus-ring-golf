import Uniform2752LargeFirstReadSieveWidth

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

theorem best_price {P : List (ℕ × Tail)} {low g : ℕ} {s : Tail}
    (entry : (g,s) ∈ P) (ok : low ≤ g) (i j : ℕ) (hj : j < CUT+1-min i CUT) :
    (levels i s).getD j 0 ≤ (bestAt i P low (CUT+1-min i CUT)).getD j 0 := by
  have aux (L : List (ℕ × Tail)) (acc : List ℕ) (size : acc.length = CUT+1-min i CUT) :
      let val := (L.foldl (fun a e => vmax a (levels i e.2)) acc).getD j 0
      acc.getD j 0 ≤ val ∧ ((g,s) ∈ L → (levels i s).getD j 0 ≤ val) := by
    induction L generalizing acc with
    | nil => simp
    | cons e L ih =>
      have step := ih (vmax acc (levels i e.2)) (by
        rw [vmax,List.length_zipWith,size,levels_width,min_self])
      have hit := step.1
      rw [vmax,getD_zipWith_max _ _ _ (by rw [size,levels_width]),if_pos (by omega)] at hit
      refine ⟨(max_le_iff.mp hit).1,fun mem => ?_⟩
      rcases List.mem_cons.mp mem with eq|mem
      · subst e
        exact (max_le_iff.mp hit).2
      exact step.2 mem
  exact (aux (P.filter fun e => decide (low ≤ e.1)) _ (List.length_replicate ..)).2
    (List.mem_filter.mpr ⟨entry,decide_eq_true ok⟩)

#print axioms best_price
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
