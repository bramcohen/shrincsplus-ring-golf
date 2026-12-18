import Uniform2754OrdinaryHistoryDrawOpen
import Uniform2754OrdinaryPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


variable {X : Type}

def totalBill (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (p : X → H → Path) (w : Path) (rule : ℕ → ℕ → Move) (depth : ℕ)
    (Y : ∀ x : Row H 8,Menu q z b x) (P : Finset X) :=
  let i := 28+d.val
  let F := fun R : Finset X => fun V => ∑ x ∈ R,laterMass rules fuel q z d m r b (p x) w V * nextBill (p x) w Y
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
    (∑ x ∈ P, verifiedSuffix d w m (p x)) ≤ totalBill rules fuel q z d m r b p w rule depth Y P := by
  refine (sum_le_sum fun x h => openPrice (m:=m) rules fuel prior hq v (hx x h) (hy x h) Y rule depth).trans ?_
  unfold firstBill totalBill
  simp only [add_mul,sum_add_distrib,sum_mul]
  apply add_le_add
  · exact (populationSum rule (fun x => nearHit (p x) w (28+d.val))
      (fun x => laterMass rules fuel q z d m r b (p x) w)
      (fun x => nextBill (p x) w Y) depth 254 _ _ _ P).le
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have e := populationSum rule (fun x => farHit (p x) w (28+d.val))
    (fun x V => laterMass rules fuel q z d m r b (p x) w (insert y V))
    (fun x => nextBill (p x) w Y) depth 254 ((openOwners r b).erase y)
    (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-(∑ j,withheld d (r j))) ∅
    (P.filter fun x => markAt (p x y) w (28+d.val) 0 0)
  rw [sum_filter] at e
  exact e.le
#print axioms combinedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
