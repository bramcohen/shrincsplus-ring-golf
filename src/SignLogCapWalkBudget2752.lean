import SignLogCapChildReserve2752

/-! The owner walk charges a production to exactly one of the pair and
menu columns. A callback can spend only the offer column. See
docs/reduction/LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open LogHeads.Bucket.Site.ChildInsert
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Budget where
  pairs : Nat
  menus : Nat
  offers : Nat
  ordinary : Nat

def Budget.blocks (a : Budget) : Nat := a.pairs + 49*a.menus + a.offers

def control (H : Nat) : Nat :=
  100*(slotsF H + H) + 100*(2*slotsF H + H) + 200*slotsF H + 67*24500 + 256

def budget (H : Nat) : Budget :=
  ⟨slotsF H - tipsL H, tipsL H, 1150000,
    4*testsQ H + 7*probesT H + 2560*24500 + 764*slotsF H +
    2630*tipsL H + 206*1150000 + 65536*14⟩

theorem exact_blocks {H : Nat} (tips : tipsL H ≤ slotsF H) :
    (budget H).blocks = slotsF H + 48*tipsL H + 1150000 := by
  unfold Budget.blocks budget
  dsimp only
  omega

theorem prices :
    (budget 4).blocks = 1678004 ∧ (budget 4).ordinary = 623781480 ∧
    (budget 5).blocks = 1627284 ∧ (budget 5).ordinary = 604194552 ∧
    (budget 6).blocks = 1861812 ∧ (budget 6).ordinary = 625627352 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem room {H : Nat} (height : H = 4 ∨ H = 5 ∨ H = 6) :
    tipsL H ≤ slotsF H ∧ control H ≤ 764*slotsF H ∧
    (budget H).blocks + 77124 ≤ 1938936 ∧
    (budget H).ordinary + 15168175 ≤ 655300207 := by
  rcases height with rfl|rfl|rfl <;> decide

#print axioms exact_blocks
#print axioms prices
#print axioms room
end Alias29.U2752.LogCap.OwnerWalk
