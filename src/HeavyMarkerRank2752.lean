import HeavyMarkerPad2752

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

abbrev Targets (z : Fin 11) := Unit ⊕ Lane (l z) (f z)

def namesAt (o : Labels l f q) (z : Fin 11) : Targets l f z ↪ All (Fin q) where
  toFun := Sum.map id (o z)
  inj' := by
    rintro (a|a) (c|c) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · cases e
    · cases e
    exact congrArg Sum.inr ((o z).injective (Sum.inr.inj e))

def ranks (x : History l f) : Slice (Targets l f) :=
  fun z => Sum.elim (fun _ => (x z).1) (fun i => ((x z).2 i).2.1)

theorem same_ranks {a x : History l f} (h : tracks l f b a x) :
    ranks l f a = ranks l f x := by
  funext z i
  cases i with
  | inl => exact (h z).1
  | inr j => exact ((h z).2 j).2.1

def weighted (P : History l f → Prop) (y : Slice (Targets l f)) :=
  ∑ x : History l f, if P x ∧ ranks l f x = y then share l f b x else 0

theorem weighted_nn (P : History l f → Prop) (y : Slice (Targets l f)) :
    0 ≤ weighted l f b P y := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact share_nn ..
  exact le_rfl

theorem weighted_one (P : History l f → Prop) (a : History l f)
    (h : ∀ x, tracks l f b a x → P x) : 1 ≤ weighted l f b P (ranks l f a) := by
  rw [← all_blocks l f b a]
  refine sum_le_sum fun x _ => ?_
  by_cases ok : tracks l f b a x
  · rw [if_pos ok,if_pos ⟨h x ok,(same_ranks l f b ok).symm⟩]
  rw [if_neg ok]
  split
  · exact share_nn ..
  exact le_rfl

theorem weighted_sum (P : History l f → Prop) :
    (∑ y, weighted l f b P y) = ∑ x, if P x then share l f b x else 0 := by
  unfold weighted
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

end MarkerTerms

#print axioms MarkerTerms.same_ranks
#print axioms MarkerTerms.weighted_nn
#print axioms MarkerTerms.weighted_one
#print axioms MarkerTerms.weighted_sum
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
