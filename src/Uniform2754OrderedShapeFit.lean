import Uniform2754OrderedVisitCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

variable {B : Bin n}

def fitsShape (σ : CarrierAccept.Shape) (c : Code) :=
  (c.groups.map Group.size).sum = σ.2.2.2.1 ∧
  draws false c.word.2 + σ.2.2.2.2.1 = σ.2.2.2.1 ∧
  (c.groups.map Group.marked).sum = σ.2.2.2.2.2

theorem markCount (ok : B.available g q f d M z) :
    ((code g d B).groups.map Group.marked).sum = B.M.card := by
  change (((B.Y.sheet g d).map (summarizeStamp B.M)).map Group.marked).sum = _
  rw [(occurrences B.M (B.Y.sheet g d)).1]
  rw [show B.M.card = ∑ _i∈B.M,(1:ℕ) by simp]
  apply sum_congr rfl
  intro i hi
  have pos := List.length_pos_iff.mpr (Colors.touched ok i hi)
  have bound := oneVisit ok i
  rw [Bin.sheet,splitRead] at bound
  omega

theorem countsFit (ok : B.available g q f d M z) :
    fitsShape (shapeOf (CarrierSupply.binBlock g d B)) (code g d B) := by
  refine ⟨?_,?_,markCount ok⟩
  · change (((B.Y.sheet g d).map (summarizeStamp B.M)).map Group.size).sum =
      ∑ i,takeBit ((B.Y.ops g d i).tags=true)
    rw [(occurrences B.M (B.Y.sheet g d)).2]
    apply sum_congr rfl
    intro i _
    have h := oneVisit ok i
    simp only [Bin.sheet,splitRead,Body.sheet,stamped_eq,Hybrid.cell,participants,
      mem_filter,mem_univ,true_and] at h ⊢
    exact unitCount (B.Y.run i) _ h
  · rw [codeWord (z:=z)]
    exact lateCount ok
#print axioms countsFit
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
