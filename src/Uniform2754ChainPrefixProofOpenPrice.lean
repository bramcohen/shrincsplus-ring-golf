import Uniform2754ChainRepairGapSplit
import Uniform2754OrdinaryGap
import Uniform2754HighSourcePartition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open Reentry.Ordinary2754

def unfinished (k : Fin 3) (n j : ℕ) (g : ℤ) : Bucket n → Ticket → Prop := fun z x =>
  ∃ y xs ys, Split (firstFrame k x j) (Event.tapes k z) (j+1) y g xs ys ∧
    xs.length + ys.length ≤ n+2 ∧ Regular (xs++ys)

theorem twoLimits : ∀ n : Fin 29, 3 ≤ n.val →
    Reentry.Ordinary2754.gapLimit n.val 44 ≤ n.val ∧ Reentry.Ordinary2754.gapLimit n.val 45 ≤ n.val := by
  decide +kernel

theorem widthLate {j : ℕ} {z : Bucket n} (lo : 3 ≤ n) (hi : n ≤ 28)
    (l : 32 ≤ j) (u : j < 34) (e : partialAt j 11 k n z x) :
    ∃ g ∈ Icc (1:ℕ) n, unfinished k n j g z x := by
  have gap : gapAt j k n z x := by
    unfold gapAt
    rw [min_eq_left (by omega : 11 ≤ 45-j)]
    exact e
  obtain ⟨y,g,xs,ys,s,len⟩ := Reentry.Ordinary2754.gapShape gap
  obtain ⟨w,_,_,roots⟩ := Many.fromGap _ _ _ _ s
  rw [show 46-(j+1)-11 = 46-(j+1+11) by omega] at roots
  have m := Reentry.Ordinary2754.rootLimit lo hi (by omega) (by omega) roots
  have pos := s.pos
  obtain ⟨a,b⟩ := twoLimits ⟨n,by omega⟩ lo
  change Reentry.Ordinary2754.gapLimit n 44 ≤ n at a
  change Reentry.Ordinary2754.gapLimit n 45 ≤ n at b
  have mx : g ≤ n := by
    rcases show j+1+11=44 ∨ j+1+11=45 by omega with v|v <;> rw [v] at m <;> omega
  refine ⟨g.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact ⟨y,xs,ys,s,len,regular s⟩

end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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

end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
