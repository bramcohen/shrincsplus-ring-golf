import HeavyOwnerEmbed2752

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

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor

def tailDates : List Hop → Finset ℕ
  | [] => ∅
  | h :: hs => Ico h.leg.start h.stop ∪ tailDates hs

theorem tail_card (hs : List Hop) : (tailDates hs).card ≤ reads hs := by
  induction hs with
  | nil => simp [tailDates,reads]
  | cons h hs ih =>
    rw [tailDates,reads]
    exact (card_union_le _ _).trans (Nat.add_le_add (by rw [Nat.card_Ico]) ih)

def dates (t u : ℕ) (hs : List Hop) := Ico t u ∪ tailDates hs

theorem dates_card (t u : ℕ) (hs : List Hop) :
    (dates t u hs).card ≤ u-t + reads hs :=
  (card_union_le _ _).trans (Nat.add_le_add (by rw [Nat.card_Ico]) (tail_card hs))

variable (S : Finset (Fin q)) (i : Fin q) (tested : Bool) (W : Finset (Tape k))

structure Cover (ps : List ℚ) where
  m : ℕ
  U : Finset ℕ
  steps : Schedule k S i tested W ps m
  size : U.card ≤ m

def idle (hi : i ∉ S) : Cover k S i tested W [] :=
  ⟨0,∅,.pending hi,le_rfl⟩

def run (hi : i ∈ S) (u : ℕ) (hd : u ≤ tapeHorizon tested) (hf : fixed k 0 u W)
    (hs : List Hop) (ps : List ℚ) (rest : followsTape (path k) W (tapeHorizon tested) u hs)
    (cost : affords hs ps) : Cover k S i tested W ps :=
  ⟨u + reads hs,dates 0 u hs,.incoming hi u hd hf hs ps rest cost,
    by simpa only [Nat.sub_zero] using dates_card 0 u hs⟩

def visitAt (hi : i ∉ S) (t u : ℕ) (y : Site) (ht : t ≤ u) (hd : u ≤ tapeHorizon tested)
    (atSite : ∀ a ∈ W, (path k a).site t = y) (hf : fixed k t u W) (p : ℚ)
    (pay : labelBudget (Event.width k) t ≤ p)
    (hs : List Hop) (ps : List ℚ) (rest : followsTape (path k) W (tapeHorizon tested) u hs)
    (cost : affords hs ps) : Cover k S i tested W (p :: ps) :=
  ⟨u-t + reads hs,dates t u hs,.first hi t u y ht hd atSite hf p pay hs ps rest cost,
    dates_card t u hs⟩

end Target.Owners

#print axioms Target.Owners.tail_card
#print axioms Target.Owners.dates_card
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
