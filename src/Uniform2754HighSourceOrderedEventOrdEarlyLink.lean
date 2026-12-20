import Uniform2754HighSourceOrderedEventOrdEarlyPartition
import Uniform2754HighSourceOrderedEventOrdEarlyRowMatch
import Uniform2754HighSourceOrderedEventOrdEarlyCheckSite
import Uniform2754HighSourceOrderedEventOrdEarlyEncoded
import Uniform2754HighSourceOrderedEventOrdEarlyNamed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open ForestJoint
set_option maxRecDepth 6000
variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {F : Field} {d : ℕ → ℚ} {s : Pin → ℝ}
  {k : ℕ} {r : Receipt} {ts : List (ℕ × ℕ)}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

def layout (r : Receipt) : Blocks.Layout :=
  ⟨inputs r,r.nodes.map Blocks.inputOf,r.tests⟩

theorem layout_tables (r : Receipt) (k : ℕ) : (layout r).tables k = r.tables k := by
  simp only [Blocks.Layout.tables,layout,Receipt.tables,tables,List.map_map]
  rfl

include hp hh hb in
theorem linked (B : Blocks Q) (hn : Skeleton.check b xs) (hl : Skeleton.layout b xs r)
    (ht : Skeleton.guards k b xs ts r) (he : Blocks.Caps F k (Ref.refs Q W 0 L) r.nodes)
    (hd : ∀ w : B.Witness, w.1 ⊆ W →
      B.Priced d s w.1 w.2.2 k (B.code (B.decodeAll path xs) w) (inputs r))
    (w : B.Witness) (hw : B.valid L W F d s w) :
    B.Linked L W F d s k (layout r) w (B.code (B.decodeAll path xs) w) := by
  have hm := mem_product.mp hw.1
  have ha := mem_powerset.mp hm.1
  have hz := (mem_product.mp hm.2).1
  have hc : Choice.score w.1 (Arm.outcome Q F w.1 L w.2.1) ≠ 0 :=
    (mul_ne_zero_iff.mp hw.2).1
  have hc' : (Arm.outcome Q F w.1 L w.2.1).cost ≠ 0 :=
    fun h => hc (by simp [Choice.score,h])
  exact ⟨hd w ha,Blocks.row_match hp hh hb B w ha hz hc' hn hl he,
    Blocks.tests_read hp hh hb B w ha hz hc ht⟩

#print axioms linked
#print axioms layout_tables
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
