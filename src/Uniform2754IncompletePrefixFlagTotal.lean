import Uniform2754IncompletePrefixFlagSides
import Uniform2754IncompletePrefixFlagPairs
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

def flagTotal (m q L h c : ℕ) (b : ℕ → Spot → ℚ) (p : ℚ) :=
  ∑ y ∈ Icc (0:ℤ) (2048-L), bothFlags q L y
    (atLevel m (fun z => p + siteBound L h c b y z))
    (atLevel m (markedFee p (siteBound L h c b y))) finishFee

theorem flagSum (m q L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 < p) :
    ∑ o ∈ pairedCoverSet m q L, repeatedUse (scalarCost L h c b p) o ≤
      flagTotal m q L h c b p := by
  have pos (o) : 0 ≤ repeatedUse (scalarCost L h c b p) o := by
    unfold repeatedUse
    split
    · exact le_rfl
    exact scalarCostNN L h c nn hp.le o
  refine (pairedSum m q L _ pos).trans (sum_le_sum fun y _ => ?_)
  have hb (z) : 0 ≤ siteBound L h c b y z := Grouped.ceilingNN _ nn _ _
  refine flagSides q L y _ _ (atLevelNN m fun z => add_nonneg hp.le (hb z))
    (atLevelNN m (markedNN hp hb)) _ finishNN _ ?_ (flagPairs m q L h c nn hp y)
  intro ab
  refine sum_nonneg fun s _ => ?_
  unfold activePrice
  split
  · exact pos _
  exact le_rfl

theorem pairedInvoice (m q L h c : ℕ) {b d : ℕ → Spot → ℚ}
    (nb : ∀ i z, 0 ≤ b i z) (nd : ∀ i z, 0 ≤ d i z)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    (scalar : flagTotal m q L h c b P.p ≤ (P.scalar : ℚ))
    (degree : ∀ e ∈ range (q+1-c), degreeTotal m q L h c e d ≤ (P.degree e : ℚ)) :
    Nonempty (OutlineInvoice (pairedCoverSet m q L) q L h c P) :=
  mixedInvoice m q L h c (pairedSub m q L) nb nd P
    ((flagSum m q L h c nb (show 0 < (P.p : ℚ) from P.positive)).trans scalar) degree

#print axioms pairedInvoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
