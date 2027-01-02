import Uniform2754OrdinaryPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


variable {X : Type}

def totalBill (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (p : X → H → Path) (w : Path) (rule : ℕ → ℕ → Move) (depth : ℕ)
    (Y : ∀ x : Row H 8,Menu q z b x) (P : Finset X) :=
  let i := 28+d.val
  let F := fun R : Finset X => fun V => ∑ x ∈ R,laterMass q z d m r b (p x) w V * nextBill (p x) w Y
  let D := ∑ j,withheld d (r j)
  let U := openOwners r b
  groupPrice rule (fun x => nearHit (p x) w i) F depth 254 U (Ordinary2754.Second.need q z (i+1) 512 - D) ∅ P +
    ∑ y ∈ U,
      groupPrice rule (fun x => farHit (p x) w i) (fun R V => F R (insert y V)) depth 254 (U.erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2-D) ∅ (P.filter fun x => markAt (p x y) w i 0 0)

theorem combinedPrice (p : X → H → Path) (P : Finset X)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (hx : ∀ x ∈ P,∀ j,Choice.Matches (p x j) w 28 (r j))
    (hy : ∀ x ∈ P,∀ j,Models (p x j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    (∑ x ∈ P, verifiedSuffix d w m (p x)) ≤ totalBill q z d m r b p w rule depth Y P := by
  refine (sum_le_sum fun x h => openPrice (m:=m) prior hq v (hx x h) (hy x h) Y rule depth).trans ?_
  unfold firstBill totalBill
  simp only [add_mul,sum_add_distrib,sum_mul]
  apply add_le_add
  · exact (populationSum rule (fun x => nearHit (p x) w (28+d.val))
      (fun x => laterMass q z d m r b (p x) w)
      (fun x => nextBill (p x) w Y) depth 254 _ _ _ P).le
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have e := populationSum rule (fun x => farHit (p x) w (28+d.val))
    (fun x V => laterMass q z d m r b (p x) w (insert y V))
    (fun x => nextBill (p x) w Y) depth 254 ((openOwners r b).erase y)
    (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-(∑ j,withheld d (r j))) ∅
    (P.filter fun x => markAt (p x y) w (28+d.val) 0 0)
  rw [sum_filter] at e
  exact e.le
#print axioms combinedPrice
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


def completeRate (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n)) : Strategy (Fin n) :=
  fun m g r => if ∀ i,before (r i) d then V m g r else
    ∑ c : Core k, ∑ a : Fin n → Core k, verifiedSuffix d (routeOf k c) m (routeOf k ∘ a)

theorem ignoreUnused (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n)) :
    maskedExit (Event.width k) d (completeRate k n d V) = maskedExit (Event.width k) d V := by
  funext x i g
  unfold maskedExit
  congr 1
  apply sum_congr rfl
  intro m _
  congr 1
  unfold jointSum
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have h := pickedBefore a t
  simp only [afterCost,completeRate,if_pos h]

theorem completeNN (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
    (nn : ∀ m g r,0 ≤ V m g r) :
    ∀ m g r,0 ≤ completeRate k n d V m g r := by
  intro m g r
  unfold completeRate
  split
  · exact nn m g r
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => verifiedNN ..

theorem unusedBound (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
    (c : Core k) (m : Paired.Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (Z : Fin n → Finset (Core k)) (N : Fin n → ℚ) (ne : ∀ j,(Z j).Nonempty)
    (nx : ∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (Z j) 8 (N j)
      (afterwards 7 g defer r j)) (bad : ¬∀ i,before (r i) d) :
    (∑ a ∈ Fintype.piFinset Z, verifiedSuffix d (routeOf k c) m (routeOf k ∘ a)) ≤
      (∏ j,N j) * completeRate k n d V m g r := by
  rw [completeRate,if_neg bad]
  have one : 1 ≤ ∏ j,N j := by
    apply Finset.one_le_prod
    intro j _
    have pos : 1 ≤ (Z j).card := card_pos.mpr (ne j)
    exact (show (1:ℚ) ≤ (Z j).card by exact_mod_cast pos).trans
      (Paired.totalHistory (widthOK k) c.1.isLt (nx j))
  refine le_trans ?_ (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => verifiedNN ..) one)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => verifiedNN ..) (mem_univ c))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => verifiedNN ..)
#print axioms ignoreUnused
#print axioms unusedBound
end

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
