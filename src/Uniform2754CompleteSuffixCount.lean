import Uniform2754CompleteSuffix
import Uniform2754HighLoadCarrierTapeBridge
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

/-- A row keeps any useful restrictions on the absolute owners. The
round itself recovers the rank words and the remaining ticket data. -/
def rowFits (B s : ℕ) (S : Tape → Fin n → Finset Seed) (H : Fin n → Bool)
    (O : Finset (Fin (n+1) → Fin 64)) (z : Bucket n × Ticket) (vs : Fin n → Role) :=
  owners z ∈ O ∧ H = (fun i => live (play (seedsOf B z.1 vs i)) (goal B (turnTape z.2)) s) ∧
    ∀ i, seedsOf B z.1 vs i ∈ S (turnTape z.2) i

/-- Count a family of physical successes through the rolling suffix.
Overlapping rows are allowed. Each row pays only its allowed owner tuples. -/
theorem suffixCount (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (A : Finset (Bucket n × Ticket)) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (Fin (n+1) → Fin 64)) (rate : J → ℚ)
    (suf : ∀ z ∈ A, HighSource.suffix k n z.2 j z.1)
    (cover : ∀ z ∈ A, ∀ vs, (∀ i, firstContact k B z.2 (z.1 i) (vs i)) →
      ∃ a, rowFits B s (S a) (H a) (O a) z vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s B q f (datesFrom s) (H a) r)) ≤ rate a) :
    (A.card : ℚ) ≤ ∑ a, rate a * Fintype.card (DrawRanks n) * Fintype.card Tape * (O a).card := by
  let V := fun z : Bucket n × Ticket =>
    (fc_roles (k:=k) (B:=B) (xt:=z.2) (b:=z.1) (by omega)).choose
  have cf (z : Bucket n × Ticket) : ∀ i, firstContact k B z.2 (z.1 i) (V z i) :=
    (fc_roles (k:=k) (B:=B) (xt:=z.2) (b:=z.1) (by omega)).choose_spec
  let R := fun z : Bucket n × Ticket => roundOf B z.1 z.2 (V z)
  let E := fun a => possible' (S a) (allEvent univ s B q f (datesFrom s) (H a)) ×ˢ O a
  let dec : DecidableEq (Round n × (Fin (n+1) → Fin 64)) := Classical.typeDecidableEq _
  have cnt : A.card ≤ (univ.biUnion E).card := by
    apply card_le_card_of_injOn (fun z => (R z, owners z))
    · intro z hz
      obtain ⟨a,o,h,p⟩ := cover z hz (V z) (cf z)
      refine mem_biUnion.mpr ⟨a,mem_univ _,?_⟩
      change (R z,owners z) ∈ possible' (S a) (allEvent univ s B q f (datesFrom s) (H a)) ×ˢ O a
      rw [mem_product]
      refine ⟨?_,o⟩
      have event : allEvent univ s B q f (datesFrom s) (H a) (R z) := by
        rw [h]
        exact allEvent_of_suffix h4 hs hB h26 (cf z) hj (suf z hz)
      simp only [possible',mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      exact ⟨p,event⟩
    intro z _ y _ e
    obtain ⟨r,o⟩ := Prod.mk.inj e
    obtain ⟨b,x⟩ := round_inj (show roundOf B z.1 z.2 (V z) = roundOf B y.1 y.2 (V y) from r)
      (by simpa [owners] using congrFun o 0) (fun i => by simpa [owners] using congrFun o i.succ)
    exact Prod.ext b x
  refine (Nat.cast_le.mpr (cnt.trans card_biUnion_le)).trans ?_
  simp only [E,Nat.cast_sum,card_product,Nat.cast_mul,countPossible']
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid a) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Convert a suffix price back into the physical units for an arbitrary
occurrence, without an extra lane multiplicity. -/
theorem suffixPrice (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (Fin (n+1) → Fin 64)) (rate : J → ℚ)
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, rowFits B s (S a) (H a) (O a) (b,x) vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s B q f (datesFrom s) (H a) r)) ≤ rate a) :
    occurrenceCost P k n ≤ Forest.Physical.CarrierBridge.price k n n (fun a => (O a).card) rate := by
  let A := (univ : Finset (Bucket n × Ticket)).filter fun z => P k n z.1 z.2
  have cnt := suffixCount (k:=k) h4 hs hB h26 hj A S H O rate
    (fun z hz => suf _ _ (mem_filter.mp hz).2)
    (fun z hz => cover _ _ (mem_filter.mp hz).2) paid
  have count : occurrenceCost P k n = Load.unitCap k *
      ((A.card : ℚ) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
    unfold occurrenceCost A
    simp only [avg,←mul_sum,←sum_div,Masks.ind]
    rw [←sum_boole,Fintype.sum_prod_type]
  rw [count,Forest.Physical.CarrierBridge.price]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right cnt (Nat.cast_nonneg _)) (Load.capPos k)) (Nat.cast_nonneg _)

#print axioms suffixCount
#print axioms suffixPrice
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
