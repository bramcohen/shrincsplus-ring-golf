import Uniform2754ChainRepairUnit
import Uniform2754ChainRepairCohort
import Uniform2754ChainRepairFactor
import Uniform2754ChainRepairTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U : Finset (Fin n)} {r : Fin n → Run} {E : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)}

def covers (n : ℕ) (E : ℕ → ℕ → ℚ) := ∀ k h, k+h≤n → 0≤E k h

theorem terminalNN (h : covers n E) (T K : Finset (Fin n)) :
    0≤terminalFee T K E := by
  have a : K.card ≤ n := by simpa using card_le_univ K
  have b : T.card ≤ n := by simpa using card_le_univ T
  unfold terminalFee
  split
  · exact h _ _ (by omega)
  exact le_rfl

def reserves (s a k l u : ℕ) (E : ℕ → ℕ → ℚ) :=
  ∑ t∈range (a-k+1),((a-k).choose t : ℚ) *
    (rental s ^ t * E k (l+t+u))

theorem countSum (s : ℕ) (K : Finset (Fin n)) (k : K ⊆ A) (l u : ℕ) (E : ℕ → ℕ → ℚ)
    (b : ℚ) :
    (∑ X∈(A \ K).powerset,b * (rental s ^ X.card * E K.card (l+X.card+u))) =
    b * reserves s A.card K.card l u E := by
  rw [←mul_sum,sum_powerset,card_sdiff_of_subset k]
  apply congrArg (b * ·)
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ _X∈(A \ K).powersetCard t,rental s ^ t * E K.card (l+t+u) :=
      sum_congr rfl fun X h => by rw [(mem_powersetCard.mp h).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset k]

def backstop (s a k N : ℕ) (Y : Wide.Repair.Offer (Fin n)) (E : ℕ → ℕ → ℚ) :=
  ∑ L∈(marksOf Y).powerset,duties s Y L *
    reserves s a k L.card (N-a-(marksOf Y).card) E

theorem fullReserve (s : ℕ) (h : covers n E) (m : r∈traces A)
    (d : Disjoint A (marksOf Y)) (u : A ∪ marksOf Y ⊆ U) :
    (∑ L∈(marksOf Y).powerset,∑ X∈(A \ final r).powerset,
      let T:=joinSet U A (marksOf Y) (final r) L X
      floorCost s Y r T * terminalFee T (final r) E) ≤
    shares A r * backstop s A.card (final r).card U.card Y E := by
  have k := (bothTraced m).2
  unfold backstop
  rw [mul_sum]
  refine sum_le_sum fun L l => ?_
  rw [←mul_assoc,←countSum s (final r) k]
  refine sum_le_sum fun X x => ?_
  let T := joinSet U A (marksOf Y) (final r) L X
  have p : final r ⊆ T := fun i v => mem_union_left _ (mem_union_left _ (mem_union_left _ v))
  have lc := mem_powerset.mp l
  have xc := mem_powerset.mp x
  refine le_trans (mul_le_mul_of_nonneg_right (joinedDuties s U m d lc xc) (terminalNN h T _)) ?_
  rw [terminalFee,if_pos p,joinCard u d k lc xc]
  exact le_of_eq (by ring)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
