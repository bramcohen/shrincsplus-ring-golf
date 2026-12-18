import Uniform2754OrdinaryHistoryProbePoolAverage
import Uniform2754OrdinaryHistoryProbeRimIndependent
import Uniform2754OrdinaryHistoryProbeOrderedPhysical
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


local instance indexProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}

abbrev SampleIndex := ↥(Tree.words 4) × ↥(Tree.words 4) × Col × UnitRank × UnitRank
def target (d : Targets J) (t : SampleIndex) := d.last t.1 t.2.1 t.2.2.1
def routed (r : Routing J) (t : SampleIndex) :=
  r t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1

theorem groupedSamples {A B C D : Type} [Fintype B] [Fintype C] [Fintype D]
    (S : Finset A) (f : A → A → B → C → D → ℚ) :
    (∑ y∈S,∑z∈S,∑ c : B,∑j : C,∑i : D,f y z c j i) =
    ∑ t : ↥S × ↥S × B × C × D,f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  rw [Fintype.sum_prod_type,←sum_attach S]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type,←sum_attach S]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]

theorem samples (a : Aligned d v r) (tot : ∑ j,v j=1) (n h : ℕ) (size : n+h≤78) :
    RimArithmetic.transfer n h =
    ∑ t : SampleIndex,scale n * Rim.paired (target d t) (twoMenu (target d t))
      (Rim.meanRate v (routed r t) (1/256) (target d t) n h) := by
  rw [pooledTarget a tot n h size]
  exact groupedSamples (Tree.words 4) (fun y z c j i =>
    scale n * Rim.paired (d.last y z c) (twoMenu (d.last y z c))
      (Rim.meanRate v (r y z c i j) (1/256) (d.last y z c) n h))

#print axioms samples
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
