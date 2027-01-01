import HeavyMarkerBound2752
import HeavyNearFactor2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners Meeting.Projection GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word)

def follows {z : Fin 11} (a x : Sample z (l z) (f z)) :=
  a.1 = x.1 ∧ Meeting.tracks (b z) a.2 x.2

def tracks (a x : History l f) := ∀ z, follows l f b (z:=z) (a z) (x z)

def share (x : History l f) := ∏ z, Meeting.share (b z) (x z).2

theorem share_nn (x : History l f) : 0 ≤ share l f b x := by
  refine prod_nonneg fun z _ => ?_
  unfold Meeting.share
  positivity

theorem one_block (z : Fin 11) (a : Sample z (l z) (f z)) :
    (∑ x : Sample z (l z) (f z), if follows l f b (z:=z) a x then Meeting.share (b z) x.2 else 0) = 1 := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem a.1 (mem_univ _)]
  · simp only [follows,true_and]
    rw [← sum_filter]
    exact Meeting.share_sum (b z) a.2 univ (fun _ _ => mem_univ _)
  intro y _ ne
  simp only [follows,ne.symm,false_and,if_false,sum_const_zero]

theorem all_blocks (a : History l f) :
    (∑ x : History l f, if tracks l f b a x then share l f b x else 0) = 1 := by
  let g := fun z (x : Sample z (l z) (f z)) =>
    if follows l f b (z:=z) (a z) x then Meeting.share (b z) x.2 else 0
  trans ∏ z, ∑ x, g z x
  · rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    split
    · rename_i h
      exact prod_congr rfl fun z _ => (if_pos (h z)).symm
    rename_i no
    obtain ⟨z,hz⟩ := not_forall.mp no
    exact (prod_eq_zero (mem_univ z) (show g z (x z) = 0 from if_neg hz)).symm
  exact prod_eq_one fun z _ => one_block l f b z (a z)

end MarkerTerms

#print axioms MarkerTerms.share_nn
#print axioms MarkerTerms.one_block
#print axioms MarkerTerms.all_blocks
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
