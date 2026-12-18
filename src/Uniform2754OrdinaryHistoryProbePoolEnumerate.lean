import Uniform2754OrdinaryHistoryProbePoolActual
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


local instance enumProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

theorem regroup {Y Z U V C B I :Type} (W:Finset Y)(X :Finset Z)
    (D:Y→Finset U)(E:Y→Z→Finset V)(F:Finset C)(G:Finset B)(R:Finset I)
    (g:Y→Z→U→V→C→B→I→I→ℚ) :
    (∑ y∈W,∑u∈D y,∑z∈X,∑v∈E y z,∑c∈F,∑b∈G,∑j∈R,∑i∈R,g y z u v c b i j) =
    ∑ y∈W,∑z∈X,∑ c∈F,∑j∈R,∑i∈R,∑u∈D y,∑v∈E y z,∑b∈G,g y z u v c b i j := by
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [sum_comm (s:=G) (t:=R)]
  simp_rw [sum_comm (s:=E y z) (t:=F), sum_comm (s:=E y z) (t:=R)]
  simp_rw [sum_comm (s:=D y) (t:=F), sum_comm (s:=D y) (t:=R)]

theorem enumerate {J : Type} (d : Targets J) (g : FullDraw→ℚ) :
    (∑ x∈(d.domainLaw (fun _ => 0)).domain,g x) =
    ∑ y∈Tree.words 4,∑z∈Tree.words 4,∑ c : Col,∑j : UnitRank,∑i : UnitRank,
    ∑ D ∈ (stack (d.first y) 36 4).powerset,∑E ∈ (stack (d.second y z) 40 4).powerset,
    ∑ B ∈ guardSet.powerset,g (draw y z D E c B i j) := by
  simp only [Targets.domainLaw,blockFamily,selections,child,guardFamily,Finset.sum_sigma,Finset.sum_product]
  exact regroup (Tree.words 4) (Tree.words 4) (fun y => (stack (d.first y) 36 4).powerset)
    (fun y z => (stack (d.second y z) 40 4).powerset) univ guardSet.powerset univ
    (fun y z D E c B i j => g (draw y z D E c B i j))

#print axioms enumerate
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
