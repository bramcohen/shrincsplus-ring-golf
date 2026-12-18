import Uniform2754ChainWarmProofJoinRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Join

def earlyCard (L q : ℕ) (d : Fin 4) (big : Bool) :=
  cards (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (program q d).early (program q d).fuel7 (earlyOp q big) (earlyPass L q big)

def joinedFront (L q : ℕ) (d : Fin 4) (c : ℕ) (m : Mask) (big : Bool) :=
  let p := earlyCard L q d big
  let x := front L q d c ∅ big
  foldPair (roll (fun i => (p i,p i)) (earlySlots m d [0,1,2,3])) x x

theorem frontCorrect (L q : ℕ) (d : Fin 4) (c : ℕ) (m : Mask) (big : Bool) :
    front L q d c m big = joinedFront L q d c m big := by
  rw [frontEq]
  unfold frontLayer
  rw [rolled _ _ _ _ _ (initial L q big)] <;> rfl

def lateCard (L q : ℕ) (big : Bool) (V : Finset Wide.Ticket → Pass) (h : ℕ) :=
  cards ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i h)
    (program q 0).late (program q 0).fuel8 (later q big) V

def joinedBack (L q h : ℕ) (v : Mask) (big : Bool) :=
  let p := lateCard L q big (Head.reduced L q big)
  let z := lateCard L q big (ordinary L q big)
  let normal := roll (fun i => (p q i,z q i)) (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i => if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then p h i else normal
  | none => normal

theorem backCorrect (L q h : ℕ) (v : Mask) (big : Bool) :
    Head.backPlain L q h v big = joinedBack L q h v big := by
  unfold Head.backPlain joinedBack
  dsimp only
  rw [rolled _ _ _ _ _ (ending L q big)] <;> rfl

theorem initialMenu (q : ℕ) (d : Fin 4) (c : ℕ) (m : Mask) (big : Bool) (n j : ℕ)
    (hj : j ≤ n) (fit : joinedFront n q d c m big n 1 < radix n) :
    initialRows q d c m big n 0 j = pull (joinedFront n q d c m big) n 0 j := by
  rw [←frontCorrect] at fit ⊢
  exact frontRead _ _ _ _ _ _ _ hj fit

theorem finalMenu (q h : ℕ) (m : Mask) (big : Bool) (n s j : ℕ)
    (hj : j ≤ n) (fit : joinedBack n q h m big n 1 < radix n) :
    finalRows q h m big n s j ≤ (n.choose s * 4^s) * pull (joinedBack n q h m big) n 0 j := by
  rw [←backCorrect] at fit ⊢
  exact Head.cap _ _ _ _ _ _ _ hj fit

#print axioms initialMenu
#print axioms finalMenu
