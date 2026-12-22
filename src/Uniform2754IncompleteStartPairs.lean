import Uniform2754IncompletePrefixFlagTotal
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

abbrev Threshold := ℤ → ℕ → Spot → ℚ

def startFlags (m q L h c : ℕ) (b : Threshold) (p : ℚ) :=
  ∑ y ∈ Icc (0:ℤ) (2048-L), bothFlags q L y
    (atLevel m (fun z => p + siteBound L h c (b y) y z))
    (atLevel m (markedFee p (siteBound L h c (b y) y))) finishFee

def startDegrees (m q L h c e : ℕ) (b : Threshold) :=
  ∑ y ∈ Icc (0:ℤ) (2048-L), bothDegrees m q L y (siteBound L h c (b y) y) (targetDegree e)

def flagged (L h c : ℕ) (b : Threshold) (p : ℚ) (o : Outline) :=
  repeatedUse (scalarCost L h c (b o.start) p) o

def unflagged (L h c : ℕ) (d : Threshold) (e : ℕ) (o : Outline) :=
  singleUse (fun a => degreeCost L h c (d o.start) a e) o

theorem flaggedNN (L h c : ℕ) {b : Threshold} (nn : ∀ y i z, 0 ≤ b y i z)
    {p : ℚ} (hp : 0 ≤ p) (o : Outline) : 0 ≤ flagged L h c b p o := by
  unfold flagged repeatedUse
  split
  · exact le_rfl
  exact scalarCostNN L h c (nn o.start) hp o

theorem startFlagSum (m q L h c : ℕ) {b : Threshold} (nn : ∀ y i z, 0 ≤ b y i z)
    {p : ℚ} (hp : 0 < p) :
    ∑ o ∈ pairedCoverSet m q L, flagged L h c b p o ≤ startFlags m q L h c b p := by
  have pos := flaggedNN L h c nn hp.le
  refine (pairedSum m q L _ pos).trans (sum_le_sum fun y _ => ?_)
  have hb (z) : 0 ≤ siteBound L h c (b y) y z := Grouped.ceilingNN _ (nn y) _ _
  refine flagSides q L y _ _ (atLevelNN m fun z => add_nonneg hp.le (hb z))
    (atLevelNN m (markedNN hp hb)) _ finishNN _ ?_ ?_
  · intro ab
    refine sum_nonneg fun s _ => ?_
    unfold activePrice
    split
    · exact pos _
    exact le_rfl
  intro u v nd
  have eq : pairedBill m q (flagged L h c b p) y (u,v) =
      pairedBill m q (repeatedUse (scalarCost L h c (b y) p)) y (u,v) := by
    unfold pairedBill
    apply sum_congr rfl
    intro s _
    unfold activePrice
    split <;> rfl
  rw [eq]
  exact flagPairs m q L h c (nn y) hp y u v nd

theorem startDegreeSum (m q L h c e : ℕ) {b : Threshold} (nn : ∀ y i z, 0 ≤ b y i z) :
    ∑ o ∈ reduced m q L, unflagged L h c b e o ≤ startDegrees m q L h c e b := by
  have pos (o : Outline) : 0 ≤ unflagged L h c b e o :=
    singleNN (degreeCostNN L h c e (nn o.start)) o
  refine (pricedBound m q L _ pos).trans (sum_le_sum fun y _ => ?_)
  have hb (z) : 0 ≤ siteBound L h c (b y) y z := Grouped.ceilingNN _ (nn y) _ _
  refine degreeSides m q L y _ hb _ (targetNN e) _ ?_ ?_
  · intro ab
    refine sum_nonneg fun s _ => ?_
    unfold activePrice
    split
    · exact pos _
    exact le_rfl
  intro u v nd
  have eq : billPairs m q (unflagged L h c b e) y (u,v) =
      billPairs m q (singleUse fun o => degreeCost L h c (b y) o e) y (u,v) := by
    unfold billPairs
    apply sum_congr rfl
    intro s _
    unfold activePrice
    split <;> rfl
  rw [eq]
  exact degreePair m q L h c e (nn y) y u v nd

#print axioms startFlagSum
#print axioms startDegreeSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
