import Uniform2752S1bLoad29
import Uniform2752S1bLoad30
import Uniform2752S1bLoad31
import Uniform2752S1bLoad32
import Uniform2752S1bLoad33
import Uniform2752S1bLoad34
import Uniform2752S1bLoad35
import Uniform2752S1bLoad36
import Uniform2752S1bLoad37
import Uniform2752S1bLoad38
import Uniform2752S1bLoad39
import Uniform2752S1bLoad40
import Uniform2752S1bLoad41
import Uniform2752S1bLoad42
import Uniform2752S1bLoad43
import Uniform2752S1bLoad44
import Uniform2752S1bLoad45
import Uniform2752FinalAssembly2752
import HeavyFinalDate2752
import Uniform2752SweepRetained
import Uniform2752SweepDonor

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false


theorem firstRetained_closed :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      W k (i + 1) * ((∑ j ∈ range 26, prob (i + 1) (fun a r =>
        deepAt j k (i + 1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i + 1)) a r)) +
          spillS (Event.width k) (i + 1)) ≤ firstPrice k (i + 1) := by
  intro k i _ hlive hhi
  have hlo : 28 < i + 1 := hlive.1
  have heq : i + 1 = 29 ∨ i + 1 = 30 ∨ i + 1 = 31 ∨ i + 1 = 32 ∨ i + 1 = 33 ∨
      i + 1 = 34 ∨ i + 1 = 35 ∨ i + 1 = 36 ∨ i + 1 = 37 ∨ i + 1 = 38 ∨
      i + 1 = 39 ∨ i + 1 = 40 ∨ i + 1 = 41 ∨ i + 1 = 42 ∨ i + 1 = 43 ∨
      i + 1 = 44 ∨ i + 1 = 45 := by omega
  rcases heq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact S1b.Load29.first_retained k
  · exact S1b.Load30.first_retained k
  · exact S1b.Load31.first_retained k
  · exact S1b.Load32.first_retained k
  · exact S1b.Load33.first_retained k
  · exact S1b.Load34.first_retained k
  · exact S1b.Load35.first_retained k
  · exact S1b.Load36.first_retained k
  · exact S1b.Load37.first_retained k
  · exact S1b.Load38.first_retained k
  · exact S1b.Load39.first_retained k
  · exact S1b.Load40.first_retained k
  · exact S1b.Load41.first_retained k
  · exact S1b.Load42.first_retained k
  · exact S1b.Load43.first_retained k
  · exact S1b.Load44.first_retained k
  · exact S1b.Load45.first_retained k

theorem middleRetained_closed :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      W k (i + 1) * (∑ j ∈ Ico 26 36, prob (i + 1) (fun a r =>
        deepAt j k (i + 1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i + 1)) a r)) ≤
        midPrice k (i + 1) := by
  intro k i _ hlive hhi
  have hlo : 28 < i + 1 := hlive.1
  have heq : i + 1 = 29 ∨ i + 1 = 30 ∨ i + 1 = 31 ∨ i + 1 = 32 ∨ i + 1 = 33 ∨
      i + 1 = 34 ∨ i + 1 = 35 ∨ i + 1 = 36 ∨ i + 1 = 37 ∨ i + 1 = 38 ∨
      i + 1 = 39 ∨ i + 1 = 40 ∨ i + 1 = 41 ∨ i + 1 = 42 ∨ i + 1 = 43 ∨
      i + 1 = 44 ∨ i + 1 = 45 := by omega
  rcases heq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact S1b.Load29.middle_retained k
  · exact S1b.Load30.middle_retained k
  · exact S1b.Load31.middle_retained k
  · exact S1b.Load32.middle_retained k
  · exact S1b.Load33.middle_retained k
  · exact S1b.Load34.middle_retained k
  · exact S1b.Load35.middle_retained k
  · exact S1b.Load36.middle_retained k
  · exact S1b.Load37.middle_retained k
  · exact S1b.Load38.middle_retained k
  · exact S1b.Load39.middle_retained k
  · exact S1b.Load40.middle_retained k
  · exact S1b.Load41.middle_retained k
  · exact S1b.Load42.middle_retained k
  · exact S1b.Load43.middle_retained k
  · exact S1b.Load44.middle_retained k
  · exact S1b.Load45.middle_retained k

theorem heavyInputs_of_sweepCap (hcap : SweepCapAll) : HeavyInputs where
  sweepRetained := sweepRetained_of_caps hcap
  firstRetained := firstRetained_closed
  middleRetained := middleRetained_closed
  finalDate := finalDate_closed

theorem hH1_of_sweepCap (hcap : SweepCapAll) : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  (heavyInputs_of_sweepCap hcap).hH1

theorem heavyInputs_closed : HeavyInputs :=
  heavyInputs_of_sweepCap SweepDonor.sweepCapAll_closed

theorem hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavyInputs_closed.hH1

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
