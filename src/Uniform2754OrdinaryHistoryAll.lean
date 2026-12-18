import Uniform2754OrdinaryHistoryEvery
import Uniform2754OrdinaryHistoryProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

def allPolicy (H : Type) [Fintype H] [DecidableEq H] (q z : ℕ) : Policy H q z :=
  fun _ b x => retain q z b x [0,1,2,3]

def allSlots (k : Fin 3) (n : ℕ) (d : Fin 4) : ℚ :=
  let u := Event.width k
  let policy := allPolicy (Fin n) n (Ordinary2754.cap n)
  min (target k n d) (Load.unitCap k * raw u 7 d (linked u table8 policy d))

theorem physicalAll (k : Fin 3) (d : Fin 4) {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 28) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ allSlots k n d :=
  le_min (combined k d lo hi)
    (linkedPrice k d le_rfl (Ordinary2754.forecast n lo hi).limits
      (T:=table8) (fun _ _ _ => le_rfl) (allPolicy (Fin n) n (Ordinary2754.cap n)))

def retainMask (q z : ℕ) (r : H → Run) (m : Paired.Mask) :
    List (Fin 4) → Finset (Plan H × ℚ)
  | [] => {(fun _ => none,1)}
  | d::ds =>
    if d ∈ m ∧ 0 < floorDue q z d (Fintype.card H) then
      let A := offers (ceilingDepth d) (floorDue q z d (Fintype.card H)) r d
      let s := (A ×ˢ retainMask q z r m ds).filter agree
      (s.image unionOf).image (pool s)
    else retainMask q z r m ds

theorem projected (q z : ℕ) (r : H → Run) (x : Row H 8) (ds : List (Fin 4)) :
    (retain q z r x ds).choices =
      retainMask q z r (maskOf 8 (fun j => .plain (r j)) x) ds := by
  have eq (i) : i ∈ maskOf 8 (fun j => .plain (r j)) x ↔ deficient r 8 x i := by
    simp [maskOf,deficient]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [retain,retainMask]
    simp only [eq]
    split <;> simp only [mergeMenus,duos,anySlot,ih]

def costsFor (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) (m : Paired.Mask) :=
  max 0 (∑ i ∈ initial q z d r b,∑ e ∈ retainMask q z b m [0,1,2,3], (i.2 * e.2) *
    pairCost (plainAfter g 8 b (fun _ => true)) u (i.1,e.1) T)

theorem allRanked (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) :
    avg (fun x => pairPrice u T d r g (allPolicy H q z g b x)) =
    ∑ m, coeff 8 (fun j => .plain (b j)) m * costsFor u q z T d r g b m := by
  rw [←reduce]
  simp only [pairPrice,allPolicy,projected,costsFor]

theorem fixedPair (u : ℕ) (g : H → Status) (o : Bids H) (f : H → Run → ℚ)
    (T : ℕ → ℕ → ℕ → ℚ) :
    totalFee u 8 g (fun b => (∏ j,f j (b j)) *
      pairCost (plainAfter g 8 b (fun _ => true)) u o (T (used b))) =
    finish T (∏ j,localSeries u 8 (g j) (f j)
      (fun r => pairWeight ((g j).after 8 (.plain r) true) u (o.1 j) (o.2 j))
      (fun r => pairStatus ((g j).after 8 (.plain r) true) (o.1 j) (o.2 j))) :=
  productFee u 8 g f
    (fun j r => pairWeight ((g j).after 8 (.plain r) true) u (o.1 j) (o.2 j))
    (fun j r => pairStatus ((g j).after 8 (.plain r) true) (o.1 j) (o.2 j)) T

#print axioms fixedPair
#print axioms allRanked
#print axioms physicalAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
