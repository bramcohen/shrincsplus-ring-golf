import HeavyMarkerPublic2752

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

open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ)

def Selected := ∀ a r, s.charge e j b a r =
  ∑ xs ∈ D, routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs (n xs) (c xs)

def matchesAt (v : Trials (Fin q)) (z : Term q) :=
  let a := (unpack q v).1
  let r := (unpack q v).2
  s.gate j a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = l ∧
    passes (firstFrame k r j) (Event.tapes k a) (j+1) z

theorem trial_pos (h : Selected s k j e b D n c) (v : Trials (Fin q))
    (pos : 0 < trial s k j e b l v) :
    trial s k j e b l v =
      ∑ z ∈ MarkerTerms.terms q D n, if matchesAt s k j l v z then amount c z else 0 := by
  have ha := active_trial s k j e b l pos
  rw [trial,if_pos ha,h _ _,public_sum]
  simp only [matchesAt,ha.1,ha.2.1,ha.2.2,true_and]

variable {N : ℕ} (d : Fin N → ↥shifts) (g : ListKey (Fin q) (endCount l) N)
  (A : All (Fin q) → Core k) (Y : Strip (All (Fin q)))
  (O : All (Fin q) → Event.Other k) (U : All (Fin q) → Bool)

def admits (z : Term q) :=
  ∃ v ∈ fibre k d g A Y O U, matchesAt s k j l v z

theorem allow (h : Selected s k j e b D n c) :
    envelope k (trial s k j e b l) d g A Y O U ≤
      ∑ z ∈ MarkerTerms.terms q D n, if admits s k j l d g A Y O U z then amount c z else 0 := by
  by_cases pos : 0 < envelope k (trial s k j e b l) d g A Y O U
  · obtain ⟨v,hv,eq⟩ := realizes _ _ _ _ _ _ _ _ pos
    rw [← eq,trial_pos s k j e b l D n c h v (eq.symm ▸ pos)]
    refine sum_le_sum fun z _ => ?_
    by_cases hit : matchesAt s k j l v z
    · rw [if_pos hit,if_pos (show admits s k j l d g A Y O U z from ⟨v,hv,hit⟩)]
    rw [if_neg hit]
    split
    · exact amount_nn _ _
    exact le_rfl
  refine (le_of_not_gt pos).trans (sum_nonneg fun z _ => ?_)
  split
  · exact amount_nn _ _
  exact le_rfl

end MarkerTerms

#print axioms MarkerTerms.trial_pos
#print axioms MarkerTerms.allow
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
