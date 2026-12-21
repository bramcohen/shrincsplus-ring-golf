import Uniform2754OrderedRibbonProduct
import Uniform2754OrderedRankTransform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

theorem darkOne (z : WordAt j) (D : Finset (Fin 4)) :
    oneWord j z D .dark = 1 := by
  let _ : Nonempty (WordAt j) := ⟨⟨0,(Paths.limits j.val).1⟩⟩
  unfold oneWord
  have ok (y : WordAt j) : avoids j z D .dark y := fun _ _ h => h.1 rfl
  simp only [Contacts.Masks.ind,ok,if_true,avgConst]

def wordRow (W : RankWord) (E : Finset (Fin 4)) (z : WordAt j) :=
  ∑ D∈Eᶜ.powerset,(-1:ℚ)^D.card * wordProduct W (oneWord j z (D∪E))

def wordRank (W : RankWord) (E : Finset (Fin 4)) :=
  avg (wordRow j W E) * wordProduct W runPart

variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {x : Colors.Chart n}

theorem wordMean (h : x.real g q f d M z) (E : Finset (Fin 4)) :
    avg (fun y => Contacts.Masks.ind (asList E = holesRow j x.run y)) *
      (∏ i,runPart (x.run i)) =
    wordRank j (runs (rankKey (anon z x).strip)) E := by
  rw [targetMean,chartProduct h runPart (by simp [runPart]),wordRank]
  congr 2
  funext w
  unfold exactRow wordRow
  apply sum_congr rfl
  intro D _
  rw [chartProduct h _ (darkOne j w (D∪E))]

#print axioms wordMean
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
