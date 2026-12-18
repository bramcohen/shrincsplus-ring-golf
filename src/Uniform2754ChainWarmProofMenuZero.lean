import Uniform2754ChainWarmProofMenuFresh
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


namespace Head

def keep (x : Tickets) : Tickets := fun n s j => if s=0 then x n 0 j else 0

def plain (v : ℕ → Ticket) (n : ℕ) : Ticket := ⟨(v n).a,(v n).b,0,0⟩

theorem replace (v : ℕ → Ticket) (x : Tickets) :
    keep (push v x) = push (plain v) (keep x) := by
  funext n s j
  cases n <;> cases s <;> simp [keep,push,plain]

theorem keepOne : keep oneTicket = oneTicket := by
  funext n s j
  cases s <;> simp [keep,oneTicket]

variable {q : ℕ} {x : Tickets} {w : Stream}

def Lift (q : ℕ) (x : Tickets) (w : Stream) := Rep q (keep x) w

def CorrectHead (q : ℕ) (f : NOp) (g : Pass) := ∀ x w, Lift q x w → Lift q (f x) (g w)

theorem seed (q : ℕ) : Lift q oneTicket one := by
  unfold Lift
  rw [keepOne]
  exact start _

theorem collected {I : Type} [DecidableEq I] {X : I → Tickets} {W : I → Stream}
    (s : Finset I) (h : ∀ i ∈ s,Lift q (X i) (W i)) :
    Lift q (∑ i ∈ s,X i) (∑ i ∈ s,W i) := by
  have e : keep (∑ i ∈ s,X i) = ∑ i ∈ s,keep (X i) := by
    funext n a j
    cases a <;> simp [keep,Finset.sum_apply]
  unfold Lift
  rw [e]
  exact total s h

theorem scaled (a : ℕ) (hx : Lift q x w) : Lift q (chargeN a x) (times a w) := by
  have e : keep (chargeN a x) = chargeN a (keep x) := by
    funext n s j
    cases s <;> simp [keep,chargeN]
  unfold Lift
  rw [e]
  exact scaleBy _ hx

theorem repeated {f : NOp} {g : Pass} (h : CorrectHead q f g) (hx : Lift q x w) (n : ℕ) :
    Lift q (many f x n) (repeatPass g w n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ _ ih

theorem prepared (R : Recipe) {V : ℕ → NOp} {W : ℕ → Pass}
    (hv : ∀ i,CorrectHead q (V i) (W i)) (hx : Lift q x w) (n h k : ℕ) :
    Lift q (cook R V x n h k) (programWord R W w n h k) := by
  induction n generalizing h k with
  | zero => exact hx
  | succ n ih =>
    rw [cook,programWord]
    by_cases z : k=0
    · simp only [if_pos z];exact hx
    simp only [if_neg z]
    cases R.quote h k with
    | stop => exact hx
    | draw =>
      apply collected
      intro i _
      exact scaled _ (hv i _ _ (ih h (k-i)))
    | split c =>
      by_cases e : k ≤ c*h
      · simp only [if_pos e]
        apply collected
        intro m _
        apply scaled
        apply repeated (hv h)
        split
        · exact hx
        exact ih _ _
      simp only [if_neg e]
      exact hx

theorem built (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) {V : Finset Wide.Ticket → NOp} {W : Finset Wide.Ticket → Pass}
    (hv : ∀ i,CorrectHead q (V i) (W i)) (hx : Lift q x w) (l : List (Fin 4)) :
    Lift q (iLayer J due rule n M V x l) (wordLayer J due rule n M W w l) := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    let C := catalogue i (J i)
    exact prepared (basket (J i) C (rule i) M)
      (V:=fun h => V (supportedAt (J i) C h)) (W:=fun h => W (supportedAt (J i) C h))
      (fun _ => hv _) ih n (Draws.ceiling (J i) C) (due i)


def reduced (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then transfer L (plain (fun n => cif (rateTicket q big A n))) else fun _ => 0

theorem reducedOk (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    CorrectHead L (lateI q big A) (reduced L q big A) := by
  intro x w h
  unfold lateI reduced Lift
  split
  · rw [replace]
    exact advance _ h
  have e : keep 0 = 0 := by funext n s j; simp [keep]
  rw [e]
  exact empty L
def backPlain (L q h : ℕ) (v : Mask) (big : Bool) :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := wordLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (reduced L q big) one (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      programWord (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => reduced L q big (supportedAt (ceilingDepth i) C n))
        one s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem backPlainOk (L q h : ℕ) (v : Mask) (big : Bool) :
    Lift L (finalRows q h v big) (backPlain L q h v big) := by
  have T := built ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) (reducedOk L q big) (seed L)
    (menuSlots (fun i => i ∈ v))
  unfold finalRows backPlain
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact T
  | some i =>
    by_cases g : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos g]
      let C := catalogue i (ceilingDepth i)
      exact prepared (basket (ceilingDepth i) C ((program q 0).late i) (later q big))
        (V:=fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        (W:=fun n => reduced L q big (supportedAt (ceilingDepth i) C n))
        (fun _ => reducedOk L q big _) (seed L) (program q 0).fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i h)
    simp only [if_neg g]
    exact T


theorem cap (q h : ℕ) (m : Mask) (big : Bool) (n s j : ℕ)
    (hj : j ≤ n) (fit : backPlain n q h m big n 1 < radix n) :
    finalRows q h m big n s j ≤ (n.choose s * 4^s) * pull (backPlain n q h m big) n 0 j := by
  have e := read (backPlainOk n q h m big) _ n 0 j le_rfl (Nat.zero_le _) hj fit
  unfold pull
  rw [e]
  exact Fresh.final _ _ _ _ n s j

#print axioms cap
