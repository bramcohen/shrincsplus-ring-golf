import Uniform2754OrdinaryHistoryProbePickSuffixLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]

def lastEval (w : Path) (a : H → Path) (u : H → Vector11)
    (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column) (p : Vector11) :=
  Masks.ind (terminal (columnRanks p b) (fun j => completePath (a j) (c j)) c u (completePath w b))

def finalEval (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column)
    (j i : UnitRank) :=
  Masks.ind (terminal (futureRank q b i j) (fun j => completePath (a j) (c j)) c u
    (futurePath w y z b.1 b.2.1))

theorem atLast (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column) :
    Reentry.avg (lastEval (futurePath w y z false false) a u c b) =
      Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j)) := by
  unfold lastEval
  rw [rankSumGoal q,swapAvg]
  apply congrArg Reentry.avg
  funext j
  apply congrArg Reentry.avg
  funext i
  exact congrArg Masks.ind (propext (sameTarget w y z b _ _ _ _))

theorem stageRank (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) :
    Reentry.avg (fun p => Reentry.avg (fun c => Reentry.avg (fun b =>
      lastEval (futurePath w y z false false) a u c b p))) =
      Reentry.avg (fun c => Reentry.avg (fun b => Reentry.avg
        (fun j => Reentry.avg (finalEval w a q y z u c b j)))) := by
  rw [swapAvg]
  apply congrArg Reentry.avg
  funext c
  rw [swapAvg]
  exact congrArg Reentry.avg (funext (atLast w a q y z u c))

#print axioms stageRank
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]
def suffixTarget (w : Path) (q : Vector11) (a : H → Path)
    (s : SampleIndex) (u : H → Vector11) (c : H → PhysicalRanks.Column) :=
  Masks.ind (terminal (routed (futureRouting q) s) (fun j => completePath (a j) (c j)) c u
    (Pool.target (futureTargets w q) s))

theorem avgPrice (g : SampleIndex → ℚ) :
    Reentry.avg g = ∑ s,Pool.scale 0 * g s := by
  have h := samplesSum
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [Reentry.avg,←mul_sum,div_eq_iff (show (Fintype.card SampleIndex:ℚ) ≠ 0 from
      left_ne_zero_of_mul_eq_one h)]
  rw [mul_comm _ (Fintype.card SampleIndex:ℚ),←mul_assoc,h,one_mul]

theorem suffixRotate (w : Path) (q : Vector11) (a : H → Path)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) :
    Reentry.avg (fun s : SampleIndex => suffixTarget w q a s u c) =
      Reentry.avg (fun y : ↥(Tree.words 4) => Reentry.avg (fun z : ↥(Tree.words 4) =>
        Reentry.avg (fun b => Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j))))) := by
  rw [avgProd]
  apply congrArg Reentry.avg
  funext y
  rw [avgProd]
  apply congrArg Reentry.avg
  funext z
  rw [avgProd]
  apply congrArg Reentry.avg
  funext b
  rw [avgProd]
  rfl

#print axioms suffixRotate
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]

theorem fourAvg {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℚ) :
    Reentry.avg (fun a => Reentry.avg (fun b => Reentry.avg (fun c => Reentry.avg (g a b c)))) =
      Reentry.avg (fun c => Reentry.avg (fun d => Reentry.avg (fun a => Reentry.avg
        (fun b => g a b c d)))) := by
  have h := swapAvg (fun x : A × B => fun y : C × D => g x.1 x.2 y.1 y.2)
  simp only [avgProd] at h
  exact h

theorem suffixAverage (w : Path) (q : Vector11) (a : H → Path) :
    Reentry.avg (fun y : ↥(Tree.words 4) => Reentry.avg (fun z : ↥(Tree.words 4) =>
      Flex.Wide.finalValue (futurePath w y z false false) a)) =
      ∑ s,Pool.scale 0 * Reentry.avg (fun u => Reentry.avg (suffixTarget w q a s u)) := by
  rw [←avgPrice]
  conv_rhs => rw [swapAvg]
  have g (u : H → Vector11) :
      Reentry.avg (fun s => Reentry.avg (suffixTarget w q a s u)) =
      Reentry.avg (fun c => Reentry.avg (fun s => suffixTarget w q a s u c)) :=
    swapAvg _
  simp_rw [g,suffixRotate]
  rw [← fourAvg (fun (y z : ↥(Tree.words 4)) u c =>
    Reentry.avg (fun b => Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j))))]
  apply congrArg Reentry.avg
  funext y
  apply congrArg Reentry.avg
  funext z
  rw [finalDraw]
  exact congrArg Reentry.avg (funext (stageRank w a q y z))

#print axioms suffixAverage
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
