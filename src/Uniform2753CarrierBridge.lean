import Uniform2754ChainRepairPhysicalRollingPrice
import Uniform2754ChainRepairPhysicalBill
import Uniform2754ChainRepairPhysicalReduction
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


namespace Forest.Physical.CarrierBridge
open Return.OrbitBill Coins Coins.Account PhysicalRanks Paired

def wins (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (univ : Finset (Bucket n × Ticket)).filter fun x =>
     completeClass j (span j) (span_le j) m k n x.1 x.2

theorem exactCount (k : Fin 3) (n j : ℕ) (m : Fin 9) :
    piece k n j m = Load.unitCap k *
      (((wins k n j m).card : ℚ) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  unfold piece occurrenceCost wins
  simp only [avg,←mul_sum,←sum_div,Contacts.Masks.ind]
  rw [←sum_boole]
  rw [Fintype.sum_prod_type]

variable {p : ℕ}
def possible (S : Fin p → Finset Seed) (P : Round p → Prop) :=
  (univ ×ˢ (univ ×ˢ Fintype.piFinset S) : Finset (Round p)).filter P

theorem countPossible (S : Fin p → Finset Seed) (P : Round p → Prop) :
    ((possible S P).card : ℚ) =
      wholeMean S (fun z => Contacts.Masks.ind (P z)) *
        Fintype.card (DrawRanks p) * Fintype.card Tape := by
  unfold possible wholeMean
  rw [←sum_boole,sum_product]
  simp only [avg,Contacts.Masks.ind,sum_product,←sum_div]
  rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]

variable {J : Type} [Fintype J]

def entries (S : J → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) :=
  univ.sigma fun i => possible (S i) (P i) ×ˢ range (copies i)

def price (k : Fin 3) (n p : ℕ) (copies : J → ℕ) (rate : J → ℚ) :=
  Load.unitCap k * ((∑ i,rate i * Fintype.card (DrawRanks p) * Fintype.card Tape *
    copies i) / Fintype.card Ticket) / Fintype.card (Bucket n)

/-- Each successful physical assignment is sent to a row, the corresponding rolling
    draw and a finite recovery code. Rank and path data may remain correlated. -/
theorem transfer (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9)
    (S : J → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) (rate : J → ℚ)
    (encode : Bucket n × Ticket → (Σ _ : J, Round p × ℕ))
    (fits : ∀ z ∈ wins k n j m,encode z ∈ entries S P copies)
    (one : Set.InjOn encode (wins k n j m : Set (Bucket n × Ticket)))
    (paid : ∀ i,wholeMean (S i) (fun z => Contacts.Masks.ind (P i z)) ≤ rate i) :
    tested k n j hi m (price k n p copies rate) := by
  right
  rw [exactCount,price]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have cnt : ((wins k n j m).card:ℚ) ≤ (entries S P copies).card :=
    Nat.cast_le.mpr (card_le_card_of_injOn encode fits one)
  apply cnt.trans
  simp only [entries,card_sigma,card_product,card_range,Nat.cast_sum,Nat.cast_mul,countPossible]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid i) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

#print axioms transfer
end Forest.Physical.CarrierBridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
