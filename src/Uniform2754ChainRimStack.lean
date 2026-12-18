import Uniform2754ChainRimCook
import Uniform2754ChainRimEarlyRows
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





def cif (r : DuoCost) : Ticket :=
  ⟨⌈|r.1.1| * 1024⌉₊,⌈|r.1.2| * 1024⌉₊,⌈|r.2.1| * (1024*2048)⌉₊,
    ⌈|r.2.2| * (1024*2048)⌉₊⟩

theorem cif_ok (r : DuoCost) : (cif r).held r :=
  ⟨Nat.le_ceil _,Nat.le_ceil _,Nat.le_ceil _,Nat.le_ceil _⟩

def advanceCost (q : ℕ) (big : Bool) (f : Weight) (_n : ℕ) : Ticket :=
  cif (padded (if big then bigReserve q else 170) f,(0,0))

theorem advance_ok (q : ℕ) (big : Bool) (f : Weight) :
    Covers q (firstOp q big f) (push (advanceCost q big f)) :=
  ticketPush fun _ _ => cif_ok _

def earlyI (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : NOp :=
  if C.Nonempty then push (advanceCost q big (menu C earlyUnit)) else fun _ => 0

def lateI (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : NOp :=
  if C.Nonempty then push (fun n => cif (rateTicket q big C n)) else fun _ => 0

theorem earlyI_ok (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    Covers q (earlyOp q big C) (earlyI q big C) := by
  unfold earlyOp earlyI
  split
  · exact advance_ok q big _
  intro a x y _ n _ s j
  simp

theorem lateI_ok (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    Covers q (later q big C) (lateI q big C) := by
  unfold later lateI
  split
  · exact ticketPush (fun _ _ => cif_ok _)
  intro a x y _ n _ s j
  simp

def oneTicket : Tickets := fun n s j => if n=0 ∧ s=0 ∧ j=0 then 1 else 0

theorem starting (q : ℕ) : Pays q 0 zeroCube oneTicket := by
  intro n _ s j
  by_cases hn : n=0
  · subst n
    by_cases hs : s=0 <;> by_cases hj : j=0 <;>
      simp [zeroCube,singletonRow,oneTicket,duplex,factor,hs,hj]
  simp [zeroCube,singletonRow,oneTicket,Ne.symm hn,hn]

def iLayer (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp) (x : Tickets) :
    List (Fin 4) → Tickets
  | [] => x
  | i::l =>
    let C := catalogue i (J i)
    cook (basket (J i) C (rule i) M) (fun h => V (supportedAt (J i) C h))
      (iLayer J due rule n M V x l) n (Draws.ceiling (J i) C) (due i)

theorem layerOk {q : ℕ} (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp) (l : List (Fin 4))
    (e : ∀ a,Covers q (M a) (V a)) :
    Pays q 0 (layer J due rule n M zeroCube l) (iLayer J due rule n M V oneTicket l) := by
  induction l with
  | nil => exact starting q
  | cons i l ih =>
    let C := catalogue i (J i)
    exact cookOk (basket (J i) C (rule i) M)
      (fun h => V (supportedAt (J i) C h))
      (fun _ => e _) ih n (Draws.ceiling (J i) C) (due i)
def stackFees (q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) : Tickets :=
  iLayer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (program q d).early (program q d).fuel7 (earlyOp q big) (earlyI q big)
      oneTicket (earlySlots m d [0,1,2,3])

def initialFees (q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :=
  let s := program q d
  let R := stamps s.first (stampOp q big d far)
  let V := fun i => push (advanceCost q big (firstMenu d far i))
  let T := cook R V (stackFees q d m big) s.depth 254 k
  if far then chargeN precision (push (advanceCost q big (anchor d)) T) else T

theorem callOk (q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Pays q 0 (call q d m big far k) (initialFees q d m big far k) := by
  have l : Pays q 0 (baseLayer q d m big) (stackFees q d m big) :=
    layerOk _ _ _ _ _ _ _ (earlyI_ok q big)
  have a := cookOk (stamps (program q d).first (stampOp q big d far))
    (fun i => push (advanceCost q big (firstMenu d far i)))
    (fun i => advance_ok q big (firstMenu d far i)) l (program q d).depth 254 k
  cases far
  · exact a
  have b := (advance_ok q big (anchor d)) _ _ _ a
  have p := payRound b 1 1 (by decide)
  have e : roundUp (0+1) 1 1 = precision := by decide
  rw [e,Nat.cast_one,div_one,one_smul] at p
  exact p

def initialRows (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2)
  initialFees q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  initialFees q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem initialOk (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    Pays q 0 (earlyRow q d count m big) (initialRows q d count m big) := by
  intro n hn s j
  unfold earlyRow initialRows
  dsimp only [Pi.add_apply]
  exact payAdd (factorOk ..).le (callOk q d m big false _ n hn s j)
    (callOk q d m big true _ n hn s j)

def finalRows (q h : ℕ) (v : Mask) (big : Bool) : Tickets :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := iLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (lateI q big) oneTicket (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      cook (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        oneTicket s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem finalOk (q h : ℕ) (v : Mask) (big : Bool) :
    Pays q 0 (lastRow q h v big) (finalRows q h v big) := by
  have base := layerOk ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 _ _ (menuSlots (fun i => i ∈ v)) (lateI_ok q big)
  unfold lastRow finalRows
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact base
  | some i =>
    by_cases z : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos z]
      let C := catalogue i (ceilingDepth i)
      exact cookOk (basket (ceilingDepth i) C ((program q 0).late i) (later q big))
        (fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        (fun _ => lateI_ok q big _) (starting q) (program q 0).fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i h)
    simp only [if_neg z]
    exact base

def actualRaw : Raw where
  F := fun q d count m big l j => (initialRows q d count m big l 0 j : ℚ) / factor l 0
  G := fun q n v big s e j => (finalRows q n v big e s j : ℚ) / factor e s

theorem menuVerified : actualRaw.expand.Ready := by
  apply Receipts.verified
  constructor
  · intro q lo hi d count hq m hm big l hl j hj
    apply (le_div_iff₀ (factorOk l 0)).mpr
    simpa only [pow_zero,mul_one] using initialOk q d count m big l hl 0 j
  intro q lo hi v n hn z big s hs e he j hj
  apply (le_div_iff₀ (factorOk e s)).mpr
  simpa only [pow_zero,mul_one] using finalOk q n v big e he s j

