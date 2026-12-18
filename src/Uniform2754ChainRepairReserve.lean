import Uniform2754ChainRepairDuties
import Uniform2754ChainRepairTable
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
#print axioms fullReserve
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

