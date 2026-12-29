import Top2752ScanFuel

/-! Step and block allowances for the lazy first pass at 2,752 bytes. -/

namespace Alias29.U2752.Top.Mem
set_option autoImplicit false

def drawPrice (l r : Shape) : Nat := 40 + 4 * (l.cap + r.cap)

def pairPrice (j : Nat) : Nat := 43 + (7 * capAt j + 8)

/-- Steps still available for visits, including an unsuccessful final draw. -/
def fuelV : Shape → St → Nat
  | .tip _, .tip es => 111 * (5 - es.length + 1)
  | .join j l r, .join es a b ss q =>
      fuelV l a + fuelV r b + (room l r ⟨a, b, ss, q⟩ + 1) * drawPrice l r +
        (capAt j - es.length) * (drawPrice l r + pairPrice j)
  | _, _ => 0

/-- Each unused slot at a tip or join pays for one block. -/
def fuelQ : Shape → St → Nat
  | .tip _, .tip es => 5 - es.length
  | .join j l r, .join es a b _ _ =>
      fuelQ l a + fuelQ r b + (capAt j - es.length)
  | _, _ => 0

def idleV (l r : Shape) (x : Half) : Nat :=
  fuelV l x.l + fuelV r x.r + (room l r x + 1) * drawPrice l r

def idleQ (l r : Shape) (x : Half) : Nat :=
  fuelQ l x.l + fuelQ r x.r

/- For any state, each remaining slot count is at most its capacity.
The following two shape-only sums use those capacities throughout. -/
def vcost : Shape → Nat
  | .tip _ => 111 * (5 + 1)
  | .join j l r =>
      vcost l + vcost r + (l.cap + r.cap + 1) * drawPrice l r +
        capAt j * (drawPrice l r + pairPrice j)

def blockCap : Shape → Nat
  | .tip _ => 5
  | .join j l r => blockCap l + blockCap r + capAt j

private theorem room_price_le (l r : Shape) (x : Half) :
    (room l r x + 1) * drawPrice l r ≤ (l.cap + r.cap + 1) * drawPrice l r :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)) _)

theorem fuel_price_le (S : Shape) (st : St) :
    fuelV S st ≤ vcost S ∧ fuelQ S st ≤ blockCap S := by
  induction S generalizing st with
  | tip j =>
    cases st with
    | tip es =>
      simp only [fuelV, fuelQ, vcost, blockCap]
      exact ⟨Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le _ _) _), Nat.sub_le _ _⟩
    | join => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | join j l r ihl ihr =>
    cases st with
    | tip => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | join es a b ss q =>
      obtain ⟨lv, lq⟩ := ihl a
      obtain ⟨rv, rq⟩ := ihr b
      simp only [fuelV, fuelQ, vcost, blockCap]
      exact ⟨Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add lv rv) (room_price_le l r ⟨a, b, ss, q⟩))
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),
        Nat.add_le_add (Nat.add_le_add lq rq) (Nat.sub_le _ _)⟩

/- The recurrence pays one extra draw at each nonroot join. The paper's
displayed sum pays two, leaving an additional 197216 steps. -/
set_option maxHeartbeats 3000000 in
theorem rootV_tight (x : Half) :
    idleV rootShapes.1 rootShapes.2 x + drawPrice rootShapes.1 rootShapes.2 + 6 ≤
      2027799506 := by
  have h := Nat.add_le_add (Nat.add_le_add (fuel_price_le rootShapes.1 x.l).1
    (fuel_price_le rootShapes.2 x.r).1) (room_price_le rootShapes.1 rootShapes.2 x)
  exact (Nat.add_le_add_right (Nat.add_le_add_right h
    (drawPrice rootShapes.1 rootShapes.2)) 6).trans (Nat.le_of_eq (by decide +kernel))

theorem rootV_le (x : Half) :
    idleV rootShapes.1 rootShapes.2 x + drawPrice rootShapes.1 rootShapes.2 + 6 ≤
      2027996722 :=
  (rootV_tight x).trans (by decide)

set_option maxHeartbeats 3000000 in
theorem rootQ_le (x : Half) : idleQ rootShapes.1 rootShapes.2 x ≤ 59570 :=
  (Nat.add_le_add (fuel_price_le rootShapes.1 x.l).2 (fuel_price_le rootShapes.2 x.r).2).trans
    (Nat.le_of_eq (by decide +kernel))

#print axioms rootV_tight
#print axioms rootV_le
#print axioms rootQ_le

end Alias29.U2752.Top.Mem
