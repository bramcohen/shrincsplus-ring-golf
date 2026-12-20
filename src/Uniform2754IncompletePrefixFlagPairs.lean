import Uniform2754IncompletePrefixFlagPrice
import Uniform2754IncompletePrefixPairedSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def atLevel (m : ℕ) (F : Spot → ℚ) (z : Spot) := if m ≤ z.1 then F z else 0

theorem atLevelNN (m : ℕ) {F : Spot → ℚ} (hF : ∀ z, 0 ≤ F z) (z : Spot) :
    0 ≤ atLevel m F z := by
  unfold atLevel
  split
  · exact hF _
  exact le_rfl

theorem flagAtLevel (m : ℕ) (F G : Spot → ℚ) {l : List Spot} {t : Finset Spot}
    (age : ∀ z ∈ l, m ≤ z.1) (sub : t ⊆ l.toFinset) :
    flagTerm (atLevel m F) (atLevel m G) finishFee ∅ l.toFinset t =
      flagTerm F G finishFee ∅ l.toFinset t := by
  unfold flagTerm
  rw [show ∏ z ∈ l.toFinset \ t, atLevel m F z = ∏ z ∈ l.toFinset \ t, F z from
    prod_congr rfl fun z hz => if_pos (age z (List.mem_toFinset.mp (mem_sdiff.mp hz).1))]
  rw [show ∏ z ∈ t, atLevel m G z = ∏ z ∈ t, G z from
    prod_congr rfl fun z hz => if_pos (age z (List.mem_toFinset.mp (sub hz)))]

theorem flagPairs (m q L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 < p) (y : ℤ) (u v : List Spot) (nd : (u++v).Nodup) :
    pairedBill m q (repeatedUse (scalarCost L h c b p)) y (u,v) ≤
      flagTrail (atLevel m (fun z => p + siteBound L h c b y z))
        (atLevel m (markedFee p (siteBound L h c b y))) finishFee (u++v) ∅ := by
  let l := u++v
  let S := pairedSets q y (u,v)
  have legal (s) (hs : s ∈ S) : GapEdges.legal l s :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).2.1
  have inj : Set.InjOn (chosen l) (S : Set (Finset Spot)) := by
    intro s hs t ht e
    rw [←recoverReturns (legal _ hs),←recoverReturns (legal _ ht),e]
  have sub : S.image (chosen l) ⊆ l.toFinset.powerset := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (chosenSub (legal _ hs))
  have hb (z) : 0 ≤ siteBound L h c b y z := Grouped.ceilingNN _ nn _ _
  have pos := flagTermNN (atLevelNN m (fun z => add_nonneg hp.le (hb z)))
    (atLevelNN m (markedNN hp hb)) l.toFinset
  rw [←flagExpansion _ _ _ _ nd]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun t _ _ => pos t)
  rw [sum_image inj]
  unfold pairedBill
  refine sum_le_sum fun s hs => ?_
  rw [activePrice]
  split
  · rename_i age
    rw [flagAtLevel m _ _ (show ∀ z ∈ l, m ≤ z.1 from age) (chosenSub (legal s hs))]
    exact flagPrice (o:=built y (u,v) s) (legal s hs) (mem_filter.mp hs).2 nd rfl
      (mem_filter.mp (mem_filter.mp hs).1).2.2 L h c nn hp
  exact pos _

#print axioms flagPairs
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
