import Uniform2753CarrierBridge
import Uniform2754HighLoadCarrierTapeRenew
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

/-! Tape-indexed carrier bridge: primed copies of `possible`, `entries`, `countPossible` and
`transfer` (Uniform2753CarrierBridge.lean) with seed pools `S : Tape → Fin p → Finset Seed`,
where the seed membership of a round `rnd` uses the pool at `rnd`'s own tape,
`rnd.2.2 ∈ piFinset (S rnd.2.1)`.  `countPossible'` keeps the `card (DrawRanks p) · card Tape`
factor by the same fibred count as `countFiber` (Uniform2754HighLoadCarrierTapeRenew.lean),
so `price`, `copies`, `owner_card` and `price_cancel` are reused unchanged, and `transfer'`
concludes the same `tested … (price …)`. -/

namespace Forest.Physical.CarrierBridge
open Return.OrbitBill Coins Coins.Account PhysicalRanks Paired

variable {p : ℕ}

/-- `possible` with the seed pool read at the round's own tape. -/
def possible' (S : Tape → Fin p → Finset Seed) (P : Round p → Prop) :=
  (univ : Finset (Round p)).filter fun z => z.2.2∈Fintype.piFinset (S z.2.1) ∧ P z

/-- `countPossible` with tape-indexed pools: the same `card (DrawRanks p) · card Tape` factor,
through `countFiber`. -/
theorem countPossible' (S : Tape → Fin p → Finset Seed) (P : Round p → Prop) :
    ((possible' S P).card : ℚ) =
      wholeMean' S (fun z => Contacts.Masks.ind (P z)) *
        Fintype.card (DrawRanks p) * Fintype.card Tape := by
  unfold possible' wholeMean'
  rw [←sum_boole]
  simp only [Contacts.Masks.ind,Fintype.sum_prod_type,ite_and,Finset.sum_ite_mem,
    Finset.univ_inter,avg,←Finset.sum_div]
  rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]

variable {J : Type} [Fintype J]

def entries' (S : J → Tape → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) :=
  univ.sigma fun i => possible' (S i) (P i) ×ˢ range (copies i)

/-- `transfer` with tape-indexed pools.  The right side is the same `price` (`countPossible'`
gives the same card factor), so the carrier price is unchanged. -/
theorem transfer' (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9)
    (S : J → Tape → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) (rate : J → ℚ)
    (encode : Bucket n × Ticket → (Σ _ : J, Round p × ℕ))
    (fits : ∀ z ∈ wins k n j m,encode z ∈ entries' S P copies)
    (one : Set.InjOn encode (wins k n j m : Set (Bucket n × Ticket)))
    (paid : ∀ i,wholeMean' (S i) (fun z => Contacts.Masks.ind (P i z)) ≤ rate i) :
    tested k n j hi m (price k n p copies rate) := by
  right
  rw [exactCount,price]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have cnt : ((wins k n j m).card:ℚ) ≤ (entries' S P copies).card :=
    Nat.cast_le.mpr (card_le_card_of_injOn encode fits one)
  apply cnt.trans
  simp only [entries',card_sigma,card_product,card_range,Nat.cast_sum,Nat.cast_mul,countPossible']
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid i) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

#print axioms countPossible'
#print axioms transfer'
end Forest.Physical.CarrierBridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
