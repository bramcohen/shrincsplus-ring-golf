import Uniform2754OrdinaryUnused
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


abbrev RowCost (H : Type) :=
  Paired.Mask → (H → Status) → (H → Choice) → (H → Run) → ℚ

def costRows (u : ℕ) (C : RowCost H) : Strategy H :=
  fun m g r => totalFee u 8 (afterwards 7 g defer r) (C m g r)

def RowBound (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n)) : Prop :=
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
    (∑ a ∈ Fintype.piFinset Z,verifiedSuffix d (routeOf k c) m (routeOf k ∘ a)) ≤
      (∏ j,N j)*C m g r b

theorem costReplay (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (lo : ∀ m g r b,0 ≤ C m g r b) (prices : RowBound k n d C) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      maskedRaw (Event.width k) d (costRows (Event.width k) C) := by
  let V := costRows (Event.width k) C
  have low : ∀ m g r,0 ≤ V m g r :=
    fun m g r => sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (lo ..)
  refine (maskedReplay k n d (completeRate k n d V) (completeNN k n d V low) ?_).trans ?_
  · intro c m S M g hp old r T A sub ne model nx
    by_cases prior : ∀ i,before (r i) d
    · rw [completeRate,if_pos prior]
      exact allRuns (widthOK k) c.1.isLt (by decide : 8 < 11)
        (fun j x h => hp j x (sub j h)) nx (verifiedSuffix d (routeOf k c) m) (C m g r)
        (fun _ => verifiedNN ..) (fun b _ => lo ..) (prices c m S M g old r T A prior sub ne model nx)
    exact unusedBound k n d V c m g r T A ne nx prior
  unfold maskedRaw
  rw [ignoreUnused]
#print axioms costReplay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
