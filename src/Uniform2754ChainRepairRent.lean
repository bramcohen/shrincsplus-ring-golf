import Uniform2754ChainRepairUnit
import Uniform2754ChainRepairCohort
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
    {Y : Wide.Repair.Offer (Fin n)}

def rental (s : ℕ) := 1/(2:ℚ)^(directLag (s+4))
theorem rentalNN (s : ℕ) : 0≤rental s := by unfold rental;positivity
theorem rental28 : rental 28=1/512 := by decide +kernel
theorem rental32 : rental 32=1/256 := by decide +kernel

def shares (A : Finset (Fin n)) (r : Fin n → Run) :=
  ∏ i∈A,directMass (r i) 1

theorem sharesNN (A : Finset (Fin n)) (r : Fin n → Run) : 0 ≤ shares A r :=
  prod_nonneg fun _ _ => by unfold directMass;positivity

theorem directBill (m : r∈traces A) (a : i∈A) :
    Credit.bill s (r i) (booked Y i) (decide (i∈T)) ≤
    directMass (r i) 1 * (if i∈T ∩ (A \ final r) then rental s else 1) := by
  have d := (traced m).2.mpr a
  obtain ⟨_,_,b⟩ := Run.span (traced m).1 d
  unfold Credit.bill Credit.move
  rw [if_pos d]
  simp only [Credit.face,Credit.done,mem_inter,mem_sdiff,a,finalTrue,true_and]
  by_cases e : ((r i).atSlot 3).live=true
  · simp [e,Credit.fee]
  by_cases t : i∈T
  · rw [if_neg e,if_pos ⟨t,e⟩,decide_eq_true t]
    change again (s+(r i).finalBit) (directMass (r i) 1) ≤ _
    rw [again,rental,mul_one_div]
    exact div_le_div_of_nonneg_left (by unfold directMass;positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold directLag;omega))
  simp [e,t,Credit.fee]

theorem directBound (s : ℕ) (Y : Wide.Repair.Offer (Fin n)) (m : r∈traces A) (T : Finset (Fin n)) :
    (∏ i∈A,Credit.bill s (r i) (booked Y i) (decide (i∈T))) ≤
    shares A r * rental s ^ (T ∩ (A \ final r)).card := by
  refine (prod_le_prod (fun i _ => Credit.billNN _ _ _ _) (fun i a => directBill m a)).trans ?_
  rw [prod_mul_distrib,prod_ite_mem]
  rw [inter_eq_right.mpr (inter_subset_right.trans sdiff_subset),prod_const]
  exact le_rfl
#print axioms directBound
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

