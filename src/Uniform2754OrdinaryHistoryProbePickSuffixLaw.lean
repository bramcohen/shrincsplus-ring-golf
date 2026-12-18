import Uniform2754OrdinaryHistoryProbePickRowMean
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

def columnRanks (q : Vector11) (b : PhysicalRanks.Column) : Seam.Ranks Vector11 :=
  ⟨Paths.ordinary,Paths.ordinary q,fun d => PhysicalRanks.word d.2.2.1,PhysicalRanks.word b.2.2.1⟩

theorem restoredEnd (a : Path) (c : PhysicalRanks.Column) :
    endAt (completePath a c) (PhysicalRanks.word c.2.2.1) = realize (a.site 44) c := by
  unfold endAt
  rw [unchangedSite a c le_rfl]
  rfl

theorem finalIff (w : Path) (a : H → Path) (u : H → Vector11) (q : Vector11)
    (b : PhysicalRanks.Column) (c : H → PhysicalRanks.Column) :
    finalEight w a ((fun i j => u j i),q) b c ↔
      terminal (columnRanks q b) (fun j => completePath (a j) (c j)) c u (completePath w b) := by
  unfold finalEight terminal
  dsimp only [columnRanks]
  apply and_congr
  · let v := fun j => completePath (a j) (c j)
    constructor
    · intro h t lo hi
      let i : Fin 8 := ⟨t-36,by omega⟩
      have h' := h i
      have e : 36 + i.val = t := by dsimp only [i];omega
      rw [e] at h'
      rcases h' with k|k
      · exact Or.inl k
      rcases k with k|k
      · exact Or.inl (visitedJoined _ _ _ _ k)
      exact Or.inr k
    intro h i
    rcases h (36+i.val) (by omega) (by omega) with k|k
    · exact Or.inl k
    exact Or.inr (Or.inr k)
  simp only [restoredEnd]

#print axioms finalIff
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


def unstrip (H : Type) : Strip H ≃ (H → Vector11) where
  toFun a j i := a i j
  invFun a i j := a j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem finalDraw [Fintype H] [DecidableEq H] (w : Path) (a : H → Path) :
    Flex.Wide.finalValue w a =
      avg (fun u : H → Vector11 => avg (fun q : Vector11 =>
        avg (fun c : H → PhysicalRanks.Column => avg (fun b : PhysicalRanks.Column =>
          Masks.ind (terminal (columnRanks q b)
            (fun j => completePath (a j) (c j)) c u (completePath w b)))))) := by
  unfold Flex.Wide.finalValue
  rw [avgProd,avgCongr (unstrip H)]
  apply congrArg avg
  funext u
  apply congrArg avg
  funext q
  change finalMean w a ((fun i j => u j i),q) = _
  simp only [finalMean,finalIff]

#print axioms finalDraw
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool
theorem goalSame (p q : Vector11) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44) :
    Paths.ordinary p t =
      Paths.ordinary (Function.update (Function.update q 9 (p 9)) 10 (p 10)) t := by
  by_cases h : t < 40
  · have e : t/4=(9:Fin 11).val := by change t/4=9;omega
    rw [Paths.ordinaryAt _ _ _ e,Paths.ordinaryAt _ _ _ e,
      Function.update_of_ne (by decide : (9:Fin 11) ≠ 10),Function.update_self]
  have e : t/4=(10:Fin 11).val := by change t/4=10;omega
  rw [Paths.ordinaryAt _ _ _ e,Paths.ordinaryAt _ _ _ e,Function.update_self]

theorem chooseRank (p q : Vector11) (b : PhysicalRanks.Column)
    (a : H → Path) (c : H → PhysicalRanks.Column) (u : H → Vector11) (w : Path) :
    terminal (columnRanks p b) a c u w ↔ terminal (futureRank q b (p 9) (p 10)) a c u w := by
  unfold terminal
  apply and_congr _ Iff.rfl
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro lo
  apply imp_congr_right
  intro hi
  unfold Contacts.Valid Contacts.GoodSend
  dsimp only [columnRanks,futureRank]
  rw [goalSame p q t lo hi]

theorem rankSumGoal (q : Vector11) (b : PhysicalRanks.Column)
    (a : H → Path) (c : H → PhysicalRanks.Column) (u : H → Vector11) (w : Path) :
    Reentry.avg (fun p : Vector11 => Masks.ind (terminal (columnRanks p b) a c u w)) =
    Reentry.avg (fun i : Fin 2025 => Reentry.avg (fun j : Fin 2025 =>
      Masks.ind (terminal (futureRank q b i j) a c u w))) := by
  let f := fun i j : Fin 2025 => Masks.ind (terminal (futureRank q b i j) a c u w)
  refine Eq.trans ?_ (Reentry.Uniform2754.HighSource.wordMean 9 10 (by decide) f)
  apply congrArg Reentry.avg
  funext p
  exact congrArg Masks.ind (propext (chooseRank p q b a c u w))

#print axioms rankSumGoal
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

theorem completedTarget (w : Path) (y z : List Bool) (b : PhysicalRanks.Column)
    (t : ℕ) (h : t ≤ 44) :
    (completePath (futurePath w y z false false) b).site t =
       (futurePath w y z b.1 b.2.1).site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    have u : t<44 := by omega
    simp only [completePath,futurePath,if_pos u]

theorem sameTarget (w : Path) (y z : List Bool) (b : PhysicalRanks.Column)
    (r : Seam.Ranks Vector11) (a : H → Path) (c : H → PhysicalRanks.Column)
    (u : H → Vector11) :
    terminal r a c u (completePath (futurePath w y z false false) b) ↔
      terminal r a c u (futurePath w y z b.1 b.2.1) := by
  apply and_congr
  · apply forall_congr'
    intro t
    apply imp_congr_right
    intro lo
    apply imp_congr_right
    intro hi
    have e : Sibling (completePath (futurePath w y z false false) b) t =
        Sibling (futurePath w y z b.1 b.2.1) t := by
      unfold Sibling
      rw [completedTarget _ _ _ _ _ hi.le]
      simp only [completePath,futurePath,if_pos hi]
    unfold Contacts.Valid Contacts.GoodSend
    rw [e]
  have e : endAt (completePath (futurePath w y z false false) b) r.last =
      endAt (futurePath w y z b.1 b.2.1) r.last := by
    unfold endAt
    rw [completedTarget _ _ _ _ _ le_rfl]
    rfl
  rw [e]

#print axioms sameTarget
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
