import Uniform2754OrdinaryHistoryProbePickShelf
import Uniform2754OrdinaryHistoryProbePickPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



def poolAt (p : X → Path) (w : Path) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :=
  if j ∈ V then (Z j).filter fun x =>
    if root=some j then markAt (p x) w (28+d.val) 0 0
    else scoreHit (p x) w d root.isSome (score j)
  else Z j

def offerAt (u : ℕ) (g : H → Status) (d : Fin 4) (M N : H → ℚ)
    (root : Option H) (score : H → ℕ) (j : H) (o : Option Wide.Ticket) (y : Bool) :=
  M j * (if root=some j then rootRate u (g j) d o y
    else scoreRate u (g j) d root.isSome (score j) o y) / N j

theorem poolSmaller (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :
    poolAt p w d Z root V score j ⊆ Z j := by
  unfold poolAt
  split
  · exact filter_subset _ _
  exact Subset.rfl

theorem poolSelected (hu : Width u) (hw : (w.site 0).val < u)
    (v : H → Status) (nz : ∀ j,(Z j).Nonempty)
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (v j))
    (g : H → Status) (M : H → ℚ) (d : Fin 4)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) (hj : j ∈ V) :
    SelectedGroup p w (poolAt p w d Z root V score j) u (g j) (M j) (N j)
      (offerAt u g d M N root score j) := by
  have pos : 0 < N j := lt_of_lt_of_le
    (Nat.cast_pos.mpr (card_pos.mpr (nz j))) (Paired.totalHistory hu hw (next j))
  refine ⟨d,?_⟩
  unfold poolAt
  rw [if_pos hj]
  by_cases h : root=some j
  · left
    refine ⟨fun a ha => ?_,fun o y => ?_⟩
    · simpa only [if_pos h] using (mem_filter.mp ha).2
    rw [offerAt,if_pos h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']
  right
  refine ⟨root.isSome,score j,fun a ha => ?_,fun o y => ?_⟩
  · simpa only [if_neg h] using (mem_filter.mp ha).2
  rw [offerAt,if_neg h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']

#print axioms poolSelected
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
