import Uniform2754CompleteRepack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]

/-- The recovery code can remember correlations between earlier ranks
and the owner tuple. Every completion of its unused late ranks is allowed. -/
def frontFits (B s : ℕ) (S : Tape → Fin n → Finset Seed) (H : Fin n → Bool)
    (O : Finset (PrefixCode n)) (z : Bucket n × Ticket) (vs : Fin n → Role) :=
  (∀ u, (owners z,front s (drawOf z) u) ∈ O) ∧
    H = (fun i => live (play (seedsOf B z.1 vs i)) (goal B (turnTape z.2)) s) ∧
    ∀ i, seedsOf B z.1 vs i ∈ S (turnTape z.2) i

/-- Count the legal prefix codes in each row. Trading the other ranks
with a free draw leaves the rolling price independent of the code. -/
theorem frontCount (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (A : Finset (Bucket n × Ticket)) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n)) (rate : J → ℚ)
    (suf : ∀ z ∈ A, HighSource.suffix k n z.2 j z.1)
    (cover : ∀ z ∈ A, ∀ vs, (∀ i, firstContact k B z.2 (z.1 i) (vs i)) →
      ∃ a, frontFits B s (S a) (H a) (O a) z vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s B q f (datesFrom s) (H a) r)) ≤ rate a) :
    (A.card : ℚ) * Fintype.card (DrawRanks n) ≤ ∑ a, rate a * Fintype.card (DrawRanks n) * Fintype.card Tape * (O a).card := by
  let V := fun z : Bucket n × Ticket =>
    (fc_roles (k:=k) (B:=B) (xt:=z.2) (b:=z.1) (by omega)).choose
  have cf (z : Bucket n × Ticket) : ∀ i, firstContact k B z.2 (z.1 i) (V z i) :=
    (fc_roles (k:=k) (B:=B) (xt:=z.2) (b:=z.1) (by omega)).choose_spec
  let E := fun a => possible' (S a) (allEvent univ s B q f (datesFrom s) (H a)) ×ˢ O a
  let dec : DecidableEq (Round n × PrefixCode n) := Classical.typeDecidableEq _
  have cnt : (A ×ˢ (univ : Finset (DrawRanks n))).card ≤ (univ.biUnion E).card := by
    apply card_le_card_of_injOn (repack B s V)
    · rintro ⟨z,u⟩ hz
      have hz' : z ∈ A := (mem_product.mp hz).1
      obtain ⟨a,o,h,p⟩ := cover z hz' (V z) (cf z)
      refine mem_biUnion.mpr ⟨a,mem_univ _,?_⟩
      let R : Round n := (front s u (drawOf z),turnTape z.2,seedsOf B z.1 (V z))
      change (R,owners z,front s (drawOf z) u) ∈
        possible' (S a) (allEvent univ s B q f (datesFrom s) (H a)) ×ˢ O a
      rw [mem_product]
      refine ⟨?_,o u⟩
      have event : allEvent univ s B q f (datesFrom s) (H a) R := by
        rw [h]
        exact frontEvent h4 hs hB h26 (cf z) hj (suf z hz') u
      simp only [possible',mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      exact ⟨p,event⟩
    exact (repackInj B s V).injOn
  rw [card_product,card_univ] at cnt
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr (cnt.trans card_biUnion_le)).trans ?_
  simp only [E,Nat.cast_sum,card_product,Nat.cast_mul,countPossible']
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid a) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)


/-- Convert a suffix price back into the physical units for an arbitrary
occurrence, without an extra lane multiplicity. -/
theorem frontPrice (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n)) (rate : J → ℚ)
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, frontFits B s (S a) (H a) (O a) (b,x) vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s B q f (datesFrom s) (H a) r)) ≤ rate a) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ a, rate a * Fintype.card Tape * (O a).card) / Fintype.card Ticket) /
        Fintype.card (Bucket n) := by
  let A := (univ : Finset (Bucket n × Ticket)).filter fun z => P k n z.1 z.2
  have cnt := frontCount (k:=k) h4 hs hB h26 hj A S H O rate
    (fun z hz => suf _ _ (mem_filter.mp hz).2)
    (fun z hz => cover _ _ (mem_filter.mp hz).2) paid
  have count : occurrenceCost P k n = Load.unitCap k *
      ((A.card : ℚ) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
    unfold occurrenceCost A
    simp only [avg,←mul_sum,←sum_div,Masks.ind]
    rw [←sum_boole,Fintype.sum_prod_type]
  have bound : (A.card : ℚ) ≤ ∑ a, rate a * Fintype.card Tape * (O a).card := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < Fintype.card (DrawRanks n) by positivity)
    rw [sum_mul]
    refine cnt.trans_eq (sum_congr rfl ?_)
    intro a _
    ring
  rw [count]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)) (Load.capPos k)) (Nat.cast_nonneg _)

#print axioms frontCount
#print axioms frontPrice
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
