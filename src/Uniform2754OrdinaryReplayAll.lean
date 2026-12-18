import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryDrawGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}



/-- A local strategy can depend on the history, both run patterns and the mask.
    No selected paths are known when choosing these rules. -/
structure Selection where
  first : ℕ → ℕ → Move
  early : Draws.Rules
  late : Draws.Rules
  depth : ℕ
  fuel7 : ℕ
  fuel8 : ℕ

def requested (k : Fin 3) (n : ℕ) (d : Fin 4) (c : Core k) (m : Paired.Mask)
    (r : Fin n → Choice) (b : Fin n → Run) (Z : Fin n → Finset (Core k)) (s : Selection) :=
  Repeated.totalBill s.early s.fuel7 n (Ordinary2754.cap n) d m r b
    (fun a : Fin n → Core k => routeOf k ∘ a) (routeOf k c) s.first s.depth
    (fun x => Draws.retain8 n (Ordinary2754.cap n) b x s.late s.fuel8 [0,1,2,3])
    (Fintype.piFinset Z)

def PriceChecks (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n)) : Prop :=
  ∀ (c : Core k) (m : Paired.Mask)
    (S : Fin n → Finset (Core k)) (M : Fin n → ℚ) (g : Fin n → Status),
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (S j) 7 (M j) (g j)) →
    ∀ (r : Fin n → Choice) (V : Fin n → Finset (Core k)) (A : Fin n → ℚ),
    (∀ j,before (r j) d) →
    (∀ j,V j ⊆ S j) → (∀ j,(V j).Nonempty) →
    (∀ j,∀ x ∈ V j,Choice.Matches (routeOf k x) (routeOf k c) 28 (r j)) →
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (V j) 8 (A j)
        (afterwards 7 g defer r j)) →
    ∀ b ∈ available (Event.width k) 8 (afterwards 7 g defer r),
    ∀ (Z : Fin n → Finset (Core k)) (N : Fin n → ℚ),
    (∀ j,Z j ⊆ V j) → (∀ j,(Z j).Nonempty) →
    (∀ j,∀ x ∈ Z j,Models (routeOf k x) (routeOf k c) 32 (b j)) →
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j)) →

    ∃ s : Selection, requested k n d c m r b Z s ≤ (∏ j,N j)*C m g r b

theorem fromPrices (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (l : 3 ≤ n) (h : n ≤ 28) (prices : PriceChecks k n d C) : RowBound k n d C := by
  intro c mask S M g old r V A prior sub ne model nx b avail Z N sz nz mz next
  obtain ⟨s,paid⟩ := prices c mask S M g old r V A prior sub ne model nx b avail Z N sz nz mz next
  have v := (Ordinary2754.forecast n l h).limits
  refine le_trans ?_ paid
  unfold requested
  apply Repeated.combinedPrice s.early s.fuel7 _ _ prior (by simp) v
  · intro x hx j
    exact model j _ (sz j (Fintype.mem_piFinset.mp hx j))
  intro x hx j
  exact mz j _ (Fintype.mem_piFinset.mp hx j)

theorem replayAll (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (l : 3 ≤ n) (h : n ≤ 28) (lo : ∀ m g r b,0 ≤ C m g r b)
    (prices : PriceChecks k n d C) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      maskedRaw (Event.width k) d (costRows (Event.width k) C) :=
  costReplay k n d C lo (fromPrices k n d C l h prices)
#print axioms replayAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
