import Uniform2754ChainBinsSupport
import Uniform2754ChainHistoryGroupStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
 {D : Support H} {F G : ℕ → Table H}
theorem profileMono {X Y : Table H} (e : ∀ s i, X s i ≤ Y s i)
  (s : H → Kind) (t : H → Fin 4) (i : ℕ) :
  profile u b s t X i ≤ profile u b s t Y i := by
 unfold profile pricing
 refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => sum_le_sum fun z _ => ?_) (by positivity)
 exact mul_le_mul_of_nonneg_left (rowMono _ _ _ _ _ _ (fun j _ => e _ j))
  (prod_nonneg fun _ _ => Group.tariffPos ..)
def blend (D : Support H) (F G : ℕ → Table H) (b : ℕ) : Table H :=
 fun s j => if D b s then min (F b s j) (G b s j) else G b s j
omit [Fintype H] [DecidableEq H] in
theorem blendLe (D : Support H) (F G : ℕ → Table H) (b : ℕ) (s : H → Kind) (j : ℕ) :
  blend D F G b s j ≤ G b s j := by
 unfold blend
 split
 · exact min_le_right ..
 exact le_rfl
omit [Fintype H] [DecidableEq H] in
omit [Fintype H] [DecidableEq H] in
theorem blendSymm (sym : ∀ e : Equiv.Perm H, ∀ s, D b (s ∘ e) ↔ D b s)
  (f : Group.Symm (F b)) (g : Group.Symm (G b)) : Group.Symm (blend D F G b) := by
 intro e s
 funext j
 simp only [blend,sym e s,f e s,g e s]
omit [Fintype H] [DecidableEq H] in
theorem blendPos (f : ∀ s, D b s → ∀ i, 0 ≤ F b s i) (g : ∀ s i, 0 ≤ G b s i)
  (s : H → Kind) (i : ℕ) : 0 ≤ blend D F G b s i := by
 unfold blend
 split
 · rename_i h
   exact le_min (f s h i) (g s i)
 exact g s i
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
