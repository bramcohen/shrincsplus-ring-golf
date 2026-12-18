import Uniform2754ChainRepairRent
import Uniform2754ChainRepairFactor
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

variable {A T U L X : Finset (Fin n)} {r : Fin n → Run} {i : Fin n}
    {Y : Wide.Repair.Offer (Fin n)}

def duties (s : ℕ) (Y : Wide.Repair.Offer (Fin n)) (L : Finset (Fin n)) :=
  ∏ i∈marksOf Y,Credit.bill s .dark (booked Y i) (decide (i∈L))

theorem dutiesNN (s : ℕ) (Y : Wide.Repair.Offer (Fin n)) (L : Finset (Fin n)) :
    0 ≤ duties s Y L := prod_nonneg fun _ _ => Credit.billNN _ _ _ _

theorem separateDuties (s : ℕ) (m : r∈traces A) (d : Disjoint A (marksOf Y)) (T : Finset (Fin n)) :
    floorCost s Y r T ≤ shares A r * rental s ^ (T ∩ (A \ final r)).card *
      duties s Y (T ∩ marksOf Y) := by
  unfold floorCost
  rw [←prod_subset (subset_univ (A ∪ marksOf Y)) (by
    intro i _ u
    obtain ⟨a,g⟩ := not_or.mp (mt mem_union.mpr u)
    have z : r i=.dark := not_not.mp (mt (traced m).2.mp a)
    have k : booked Y i=none := by
      cases p : booked Y i with
      | none => rfl
      | some t => exact (g ((bookedIn Y i).mp (by simp [p]))).elim
    rw [z,k]
    rfl),prod_union d]
  have e : (∏ i∈marksOf Y,Credit.bill s (r i) (booked Y i) (decide (i∈T))) =
      duties s Y (T ∩ marksOf Y) := by
    refine prod_congr rfl fun i h => ?_
    have z : r i=.dark := not_not.mp (mt (traced m).2.mp (disjoint_right.mp d h))
    simp only [z,mem_inter,h,and_true]
  rw [e]
  exact mul_le_mul_of_nonneg_right (directBound _ _ m _) (dutiesNN _ _ _)

theorem joinedDuties (s : ℕ) (U : Finset (Fin n)) (m : r∈traces A) (d : Disjoint A (marksOf Y))
    (l : L ⊆ marksOf Y) (x : X ⊆ A \ final r) :
    floorCost s Y r (joinSet U A (marksOf Y) (final r) L X) ≤
      shares A r * rental s ^ X.card * duties s Y L := by
  let T := joinSet U A (marksOf Y) (final r) L X
  have k := (bothTraced m).2
  have a : T ∩ (A \ final r)=X := by
    ext i
    have u : i∈L → i∈marksOf Y := fun h => l h
    have v : i∈X → i∈A ∧ i∉final r := fun h => mem_sdiff.mp (x h)
    have b : i∈A → i∉marksOf Y := fun h => disjoint_left.mp d h
    simp only [T,joinSet,mem_union,mem_sdiff,mem_inter]
    tauto
  have b : T ∩ marksOf Y=L := by
    ext i
    have u : i∈L → i∈marksOf Y := fun h => l h
    have v : i∈X → i∈A := fun h => (mem_sdiff.mp (x h)).1
    have o : i∈final r → i∈A := fun h => k h
    have f : i∈A → i∉marksOf Y := fun h => disjoint_left.mp d h
    simp only [T,joinSet,mem_union,mem_sdiff,mem_inter]
    tauto
  have z := separateDuties s m d T
  rwa [a,b] at z
#print axioms joinedDuties
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

