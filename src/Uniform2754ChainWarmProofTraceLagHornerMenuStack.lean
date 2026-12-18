import Uniform2754ChainWarmProofTraceLagHornerMenuBasket
import Uniform2754ChainWarmProofTraceLagHornerMenuFirst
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
namespace Scalar
namespace Direct
namespace General

abbrev TicketRates := Finset Wide.Ticket → ℕ → Ticket

def stack (q L : ℕ) (J due slot : Fin 4 → ℕ)
    (M : Finset Wide.Ticket → Op) (V : TicketRates) :=
  wordLayer J due (fun i => PhysicalSum.ChainRim.rule q (slot i)) 521 M
    (fun A => transfer L (V A)) one

def stackPrices (q L B : ℕ) (J due slot : Fin 4 → ℕ) (M : Finset Wide.Ticket → Op) (V : TicketRates) :
    List (Fin 4) → ℕ → ℕ
  | [],n => if n=0 then 1 else 0
  | i::l,n =>
    if n > 10 then stack q L J due slot M V (i::l) n B else
    let C := catalogue i (J i)
    let inside := stackPrices q L B J due slot M V l
    let F := fun h b => fee L B (V (supportedAt (J i) C h) b)
    basketValue q (slot i) (J i) C F inside n (due i)

theorem stackEq (q L B : ℕ) (J due slot : Fin 4 → ℕ)
    (M : Finset Wide.Ticket → Op) (V : TicketRates) (l : List (Fin 4))
    (n : ℕ)
    (hc : ∀ i, Draws.ceiling (J i) (catalogue i (J i)) + 10 < 521) :
    stack q L J due slot M V l n B = stackPrices q L B J due slot M V l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [stackPrices]
    split
    · rfl
    let C := catalogue i (J i)
    let w := stack q L J due slot M V l
    let A := stackPrices q L B J due slot M V l
    have eq (k : ℕ) : w k B = A k := ih k
    rw [stack,wordLayer]
    exact basketEq L B q (slot i) (J i) C M (fun h => V (supportedAt (J i) C h))
      w _ A (fun _ _ => rfl) eq (due i) n (by have := hc i;unfold C;omega)

#print axioms stackEq

def earlyStart (L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  stackPrices q L B (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (fun i => 4+i.val) (earlyOp q big) (earlyOffer q big) (earlySlots m d [0,1,2,3])

theorem fullFront (L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool)
    (n : ℕ) (hn : n ≤ 28) :
    BatchMenu.front L q d k m big n B =
      combinedPrice L B q d k big (earlyStart L B q d m big) n := by
  refine projected _ _ _ _ _ _ _ _ ?_ _ hn
  intro t
  have hv : earlyPass L q big = (fun A => transfer L (earlyOffer q big A)) :=
    funext (earlyTransfer L q big)
  rw [frontLayer,hv]
  unfold earlyStart
  rw [←stackEq]
  · rfl
  decide +kernel

#print axioms fullFront

def lateStart (L B q l : ℕ) (m : Mask) (big : Bool) :=
  stackPrices q L B ceilingDepth
    (fun i => floorDue q (Ordinary2754.cap q) i l)
    (fun i => 8+i.val) (later q big) (lateOffer q big) (menuSlots (fun i => i ∈ m))

theorem fullTail (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :
    wordLayer ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i l)
        (program q 0).late (program q 0).fuel8 (later q big) (latePass L q big)
        one (menuSlots (fun i => i ∈ m)) n B = lateStart L B q l m big n := by
  have hv : latePass L q big = (fun A => transfer L (lateOffer q big A)) :=
    funext (lateTransfer L q big)
  rw [hv]
  unfold lateStart
  rw [←stackEq]
  · rfl
  decide +kernel

#print axioms fullTail

def soloValue (L B q l : ℕ) (i : Fin 4) (big : Bool) (n : ℕ) :=
  let C := catalogue i (ceilingDepth i)
  if n > 10 then
    programWord (basket (ceilingDepth i) C ((program q 0).late i) (later q big))
      (fun h => latePass L q big (supportedAt (ceilingDepth i) C h))
      one 521 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i l) n B
  else
  let F := fun h b => fee L B (lateOffer q big (supportedAt (ceilingDepth i) C h) b)
  basketValue q (8+i.val) (ceilingDepth i) C F (fun k => if k=0 then 1 else 0)
    n (floorDue q (Ordinary2754.cap q) i l)

def rearValue (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  match Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i) then soloValue L B q l i big n
    else lateStart L B q q m big n
  | none => lateStart L B q q m big n

theorem fullBack (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) (hn : n ≤ 28) :
    BatchMenu.back L q l m big n B = rearValue L B q l m big n := by
  unfold BatchMenu.back rearValue
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | none => exact fullTail L B q q m big n
  | some i =>
    by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i)
    · simp only [if_pos h]
      let C := catalogue i (ceilingDepth i)
      have hi : ∀ u : Fin 4,Draws.ceiling (ceilingDepth u) (catalogue u (ceilingDepth u)) + 10 < 521 :=
        by decide +kernel
      by_cases hn' : n > 10
      · simp only [soloValue,if_pos hn']
        rfl
      simp only [soloValue,if_neg hn',lateTransfer]
      exact basketEq L B q (8+i.val) (ceilingDepth i) C (later q big)
        (fun z => lateOffer q big (supportedAt (ceilingDepth i) C z)) one _ _
        (fun _ _ => rfl) (fun _ => rfl) (floorDue q (Ordinary2754.cap q) i l) n
        (by have := hi i;unfold C;omega)
    simp only [if_neg h]
    exact fullTail L B q q m big n

#print axioms fullBack
