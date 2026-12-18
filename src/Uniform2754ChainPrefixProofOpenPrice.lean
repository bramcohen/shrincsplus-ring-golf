import Uniform2754ChainPrefixProofOpenEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open Reentry.Ordinary2754


def byWidth (j g : ℕ) : Occurrence := fun k n z x =>
  partialAt j 11 k n z x ∧ unfinished k n j g z x

theorem addWidths {j : ℕ} (lo : 3 ≤ n) (hi : n ≤ 28) (l : 32 ≤ j) (u : j < 34) :
    occurrenceCost (partialAt j 11) k n ≤
      ∑ g ∈ Icc 1 n, occurrenceCost (byWidth j g) k n := by
  let f := fun g (z : Bucket n) (x : Ticket) => Masks.ind (byWidth j g k n z x)
  have indLe (z : Bucket n) (x : Ticket) :
      Masks.ind (partialAt j 11 k n z x) ≤ ∑ g ∈ Icc 1 n, f g z x := by
    have nn : ∀ g ∈ Icc 1 n, 0 ≤ f g z x := by
      intro g _
      unfold f Masks.ind
      split <;> norm_num
    unfold Masks.ind
    split
    · rename_i e
      obtain ⟨g,m,h⟩ := widthLate lo hi l u e
      refine le_trans ?_ (single_le_sum nn m)
      have ok : byWidth j g k n z x := ⟨e,h⟩
      rw [show f g z x = 1 by unfold f Masks.ind;rw [if_pos ok]]
    · exact sum_nonneg nn
  let F := fun g (z : Bucket n) => Load.unitCap k * avg (f g z)
  have eq : (∑ g ∈ Icc 1 n, occurrenceCost (byWidth j g) k n) =
      avg (fun z => ∑ g ∈ Icc 1 n, F g z) := by
    change (∑ g ∈ Icc 1 n, avg (F g)) = _
    unfold avg
    rw [←sum_div, sum_comm]
  rw [eq]
  apply avgMono
  intro z
  unfold F
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have ex : (∑ g ∈ Icc 1 n, avg (f g z)) =
      avg (fun x => ∑ g ∈ Icc 1 n, f g z x) := by
    unfold avg
    rw [←sum_div,sum_comm]
  rw [ex]
  exact avgMono (indLe z)

#print axioms addWidths
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
