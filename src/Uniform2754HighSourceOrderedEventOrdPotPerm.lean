import Uniform2754HighSourceOrderedEventOrdRunsOfRS
import Uniform2754HighSourceOrderedEventOrdSliceStep
/-!
The gas weight and the slice potential depend only on the multiset of run lengths (amine).
DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Stacked on `OrdRunsOfRS` (so on the whole `runsOf` stack) and Dan's `OrdSliceStep`.

* `listPot_eq_prod` : `listPot Lam kap l = (l.map (runPot Lam kap)).prod`.
* `listPot_perm`, `listPot_of_coe_eq` : permutation (equal multiset) invariance.
* `slicePot_perm`, `gasWt_perm` : the same for `slicePot` and `gasWt` (`u ^ l.length`).
* `listPot_runsOfZ_image_add`, `listPot_runsOfZ_image_sh` : rotating the cycle (translation of chain values, or `sh`) does not change
  the potential of the run list: the multiset invariance of `OrdRunsOfRot` is all that the potential needs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem listPot_eq_prod (Lam kap : ℝ) : ∀ l : List ℕ, listPot Lam kap l = (l.map (runPot Lam kap)).prod := by
  intro l
  induction l with
  | nil => simp [listPot]
  | cons n l ih => simp [listPot, ih]

theorem listPot_perm (Lam kap : ℝ) {l l' : List ℕ} (h : l.Perm l') : listPot Lam kap l = listPot Lam kap l' := by
  rw [listPot_eq_prod, listPot_eq_prod]
  exact (h.map _).prod_eq

theorem listPot_of_coe_eq (Lam kap : ℝ) {l l' : List ℕ} (h : (l : Multiset ℕ) = (l' : Multiset ℕ)) :
    listPot Lam kap l = listPot Lam kap l' :=
  listPot_perm Lam kap (Multiset.coe_eq_coe.1 h)

theorem slicePot_perm (Lam kap Xi : ℝ) (S : Finset Site) (ρ : Finset (ZMod 2049)) {l l' : List ℕ}
    (h : l.Perm l') : slicePot Lam kap Xi S ρ l = slicePot Lam kap Xi S ρ l' := by
  unfold slicePot
  rw [listPot_perm Lam kap h]

theorem gasWt_perm (u Xi : ℝ) (a : Site → ℝ) (At : Finset (ZMod 2049)) (S' : Finset Site) {l l' : List ℕ}
    (h : l.Perm l') : gasWt u Xi a At S' l = gasWt u Xi a At S' l' := by
  unfold gasWt
  rw [h.length_eq]

theorem listPot_runsOfZ_image_add (Lam kap : ℝ) (P : Finset (ZMod 2049)) (d : ZMod 2049) :
    listPot Lam kap (runsOfZ (P.image (fun y => y + d))) = listPot Lam kap (runsOfZ P) :=
  listPot_of_coe_eq Lam kap (runsOfZ_image_add P d)

theorem listPot_runsOfZ_image_sh (Lam kap : ℝ) (S : Finset Site) :
    listPot Lam kap (runsOfZ ((S.image sh).image cc)) = listPot Lam kap (runsOfZ (S.image cc)) :=
  listPot_of_coe_eq Lam kap (runsOfZ_image_sh S)

#print axioms listPot_eq_prod
#print axioms listPot_perm
#print axioms listPot_of_coe_eq
#print axioms slicePot_perm
#print axioms gasWt_perm
#print axioms listPot_runsOfZ_image_add
#print axioms listPot_runsOfZ_image_sh
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
