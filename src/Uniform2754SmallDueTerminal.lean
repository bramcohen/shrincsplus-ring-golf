import Uniform2754SmallDueLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
def selected (d : Fin 4) (incoming first : Bool) :=
  (Partial.missing d).filter (fun m => first=false ∨ (Partial.due incoming d m).Nonempty)

def ask (u k : ℕ) (d : Fin 4) (C : RowCost H) (incoming first : Bool) (g : H → Status) :=
  avg fun x => max 0 (∑ m ∈ selected d incoming first,
    maskKept g u k (stencil 7 x) (Partial.due incoming d m) m C)

theorem priorExit (u k : ℕ) (d : Fin 4) (C : RowCost H) (i j : Bool) (g : H → Status) :
    keptRoll u k d C 0 i j g = ask u k d C i false g := by
  simp [keptRoll,exitKept,ask,selected]

theorem newExit (u k : ℕ) (d : Fin 4) (C : RowCost H) (g : H → Status) :
    Ordinary2754.Triple.Seam.PhysicalSum.Bands.firstLoss u k d C 3 7 g =
    ask u k d C false true g := by
  rw [Ordinary2754.Triple.Seam.PhysicalSum.Bands.firstLoss,if_pos (by decide)]
  simp [ask,selected,sum_filter]

def quoted (u k : ℕ) (C : RowCost H) (g : H → Status) (l m : Mask)
    (x : Bits 4) (p : Pick H) : ℚ :=
  base g u 7 (stencil 7 x) l
    (History2754Arrival.kept (b:=7) k l g (Partial.afterCost 7 m (lastKept u k C m) g)) p /
    (radix 7:ℚ)^Fintype.card H

def terminalPanel (u k : ℕ) (d : Fin 4) (C : RowCost H) (i first : Bool)
    (g : H → Status) (p : Pick H) :=
  avg fun x => max 0 (∑ m ∈ selected d i first,
    quoted u k C g (Partial.due i d m) m x p)

theorem splitPanel (u k : ℕ) (d : Fin 4) (C : RowCost H) (i first : Bool) (g : H → Status) :
    ask u k d C i first g ≤ ∑ p, weight g u 7 p * terminalPanel u k d C i first g p := by
  unfold terminalPanel ask
  simp_rw [←avgTimes,←avgSeries]
  apply avgMono
  intro x
  have nn (p : Pick H) : 0 ≤ weight g u 7 p := prod_nonneg fun _ _ => rateNonneg ..
  apply max_le
  · exact sum_nonneg fun p _ => mul_nonneg (nn p) (le_max_left ..)
  unfold maskKept
  simp_rw [selection,sum_div,mul_div_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (nn p)
#print axioms splitPanel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
