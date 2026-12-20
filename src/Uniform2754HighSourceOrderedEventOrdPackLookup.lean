import Alias29FastRowsProof
import Uniform2754HighSourceOrderedEventOrdPackTarget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (b : Fin 11) (u : WordIndex b) (T : Days)

def threshold (i : Fin 4) := if i ∈ T then wordDigits b u i else Paths.cap b.val + 1

theorem threshold_le (i : Fin 4) : threshold b u T i ≤ Paths.cap b.val+1 := by
  unfold threshold
  split
  · exact (Paths.bounded _ _ _).trans (Nat.le_succ _)
  exact le_rfl

def lookup :=
  let m := threshold b u T
  _root_.Alias29.FastRows.cnt b.val (m 0) (m 1) (m 2) (m 3)

theorem lookup_eq : lookup b u T = weights b u T := by
  unfold lookup
  rw [Paths.cntFast,Paths.cnt_eq b.val (threshold b u T) (threshold_le b u T),
    Paths.exactCount b.val (threshold b u T) (threshold_le b u T)]
  unfold admitted weights winCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h d hd
    simpa only [threshold,if_pos hd,wordDigits] using h d
  intro h d
  by_cases hd : d ∈ T
  · rw [threshold,if_pos hd]
    exact h d hd
  rw [threshold,if_neg hd]
  exact Nat.lt_succ_of_le (Paths.bounded _ _ _)

#print axioms lookup_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
