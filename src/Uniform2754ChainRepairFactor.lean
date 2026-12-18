import Uniform2754ChainRepairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A T : Finset (Fin n)} {r : Fin n → Run} {i : Fin n}
    {Y : Wide.Repair.Offer (Fin n)} {c : Fin n → Credit}

def floorCost (s : ℕ) (Y : Wide.Repair.Offer (Fin n)) (r : Fin n → Run) (T : Finset (Fin n)) :=
  ∏ i,Credit.bill s (r i) (booked Y i) (decide (i∈T))

def pastCost (c : Fin n → Credit) (T : Finset (Fin n)) :=
  ∏ i,(c i).fee (decide (i∈T))

theorem bookedIn (Y : Wide.Repair.Offer (Fin n)) (i : Fin n) :
    (booked Y i).isSome=true ↔ i∈marksOf Y := by
  cases h : booked Y i with
  | none => simp [bookedNone h]
  | some t =>
    have e : i∈marksOf Y := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,bookedSome h,rfl⟩)
    simp [e]

theorem debitHere (m : r∈traces A) :
    Credit.debit (r i) (booked Y i) (decide (i∈T))=decide (i∈T ∪ (A ∪ marksOf Y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Credit.debit,Bool.or_eq_true,decide_eq_true_eq,bookedIn,(traced m).2,mem_union]
  tauto

theorem costLow (s : ℕ) (Y : Wide.Repair.Offer (Fin n)) (r : Fin n → Run) (T : Finset (Fin n)) :
    0≤floorCost s Y r T := prod_nonneg fun _ _ => Credit.billNN _ _ _ _

theorem costTransfer (s : ℕ) (m : r∈traces A) (h : ∀ i,(c i).clean) :
    pastCost (billStep s c r Y) T ≤
      pastCost c (T ∪ (A ∪ marksOf Y)) * floorCost s Y r T := by
  unfold pastCost floorCost
  rw [←prod_mul_distrib]
  refine prod_le_prod (fun i _ => Credit.cleanMove (h i) _ _ _ _) ?_
  intro i _
  rw [←debitHere m]
  exact Credit.transfer _ _ (h i)

theorem blankCost (T : Finset (Fin n)) : pastCost (blankBill n) T=(2^46:ℚ)^n := by
  change (∏ _i : Fin n,(2^46:ℚ))=_
  rw [prod_const,card_univ,Fintype.card_fin]
#print axioms costTransfer
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

