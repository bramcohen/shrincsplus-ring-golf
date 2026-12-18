import Uniform2754ChainRimStack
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

namespace Shift

def shell4 (q : ℕ) : Context := ⟨q,0,0,0,0,0,4,[]⟩

def rawLast4 (q : ℕ) (big : Bool) (s : ℕ) (v : Cards) :=
  selectRow v.length (availableCards v)
    (duplex (finalRates (shell4 q) (if big then 13 else 0) 0 v) s)

theorem rightExact4 (b : Region) (q s r : ℕ) (v : Cards) :
    latePart (shell4 q) b q s r v = rightFeature b q s r (rawLast4 q b.high s v) := by
  unfold rightFeature rawLast4
  rw [selectFeature]
  by_cases p : b.right v.length
  · have e : lateK (shell4 q).load b.padding v.length =
        lateK (shell4 q).load (if b.high then 13 else 0) 0 := by
      cases b <;> simp [Region.right,Region.padding,Region.high,lateK] at p ⊢
      omega
    have x : finalRates (shell4 q) b.padding v.length v =
        finalRates (shell4 q) (if b.high then 13 else 0) 0 v := by
      cases v <;> simp only [finalRates,e]
    simp only [latePart,p,true_and,rightLane,x,secondTable,rightWeight]
    split_ifs <;> first | tauto | simp_all
  simp [latePart,p,rightWeight]

def rateTicket4 (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) (n : ℕ) :=
  endPair 4 (if n=0 then 12 else if big then bigReserve q else 104) C

def back4 (q : ℕ) (big : Bool) (v : Cards) : Cube :=
  singletonRow v.length (availableCards v)
    (duplex (finalRates (shell4 q) (if big then 13 else 0) 0 v.reverse))

theorem backCons4 (q : ℕ) (big : Bool) (v : Cards) (C : Finset Wide.Ticket) :
    back4 q big (C::v) =
      if C.Nonempty then addTicket (rateTicket4 q big C) (back4 q big v) else fun _ _ _ => 0 := by
  have av : availableCards (C::v) ↔ C.Nonempty ∧ availableCards v := by simp [availableCards]
  unfold back4
  by_cases h : C.Nonempty
  case neg => funext n; simp [av,h,singletonRow]
  have e : finalRates (shell4 q) (if big then 13 else 0) 0 (C::v).reverse =
      finalRates (shell4 q) (if big then 13 else 0) 0 v.reverse ++ [rateTicket4 q big C v.length] := by
    rw [List.reverse_cons,←show v.reverse.length=v.length from List.length_reverse]
    cases v.reverse with
    | nil => rfl
    | cons x l => cases big <;> simp [finalRates,rateTicket4,lateK,shell4]
  rw [if_pos h,e,snocEq,addSingleton,List.length_cons]
  simp [av,h]

theorem backEq4 (q : ℕ) (big : Bool) (v : Cards) (n s j : ℕ) :
    back4 q big v n s j =
    selectRow v.reverse.length (availableCards v.reverse)
      (duplex (finalRates (shell4 q) (if big then 13 else 0) 0 v.reverse) s) n j := by
  have e : availableCards v.reverse ↔ availableCards v := by simp [availableCards]
  by_cases z : v.length = n ∧ availableCards v <;>

    simp only [back4,singletonRow,selectRow,List.length_reverse,e,z,true_and,↓reduceIte]

def later4 (q : ℕ) (big : Bool) (a : Finset Wide.Ticket) : Op :=
  if a.Nonempty then op (rateTicket4 q big a) else 0

theorem backStack4 (q : ℕ) (big : Bool) (v : Cards) :
    back4 q big v = stack (later4 q big) v zeroCube := by
  induction v with
  | nil =>
    change singletonRow 0 (availableCards []) _ = zeroCube
    rw [show availableCards [] = True by simp [availableCards]]
    rfl
  | cons a v ih =>
    rw [backCons4,ih,stack,LinearMap.comp_apply,later4]
    split <;> rfl

def lastRow4 (q h : ℕ) (v : Mask) (big : Bool) : Cube :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := layer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later4 q big) zeroCube (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      bake (basket (ceilingDepth i) (catalogue i (ceilingDepth i)) (s.late i) (later4 q big))
        zeroCube s.fuel8 (Draws.ceiling (ceilingDepth i) (catalogue i (ceilingDepth i)))
        (floorDue q z i h)
    else tail
  | none => tail

theorem lastEq4 (q h : ℕ) (v : Mask) (big : Bool) (s n j : ℕ) :
    lateQuote q q h v (program q 0) (fun x => rawLast4 q big s x n j) =
    lastRow4 q h v big n s j := by
  unfold lateQuote rawLast4
  simp_rw [←backEq4,backStack4]
  have u : atLeaves (fine q (Ordinary2754.cap q) q h (fun i => i ∈ v)
      (program q 0).late (program q 0).fuel8) (fun x => stack (later4 q big) x zeroCube) =
      lastRow4 q h v big := by
    unfold fine lastRow4
    dsimp only
    cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
    | none => exact stackLeaves ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q) (program q 0).late (program q 0).fuel8 (later4 q big) zeroCube (menuSlots (fun i => i ∈ v))
    | some i =>
      by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
      · simp only [if_pos h]; exact buildBasket ..
      simp only [if_neg h]; exact stackLeaves ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q) (program q 0).late (program q 0).fuel8 (later4 q big) zeroCube (menuSlots (fun i => i ∈ v))
  exact congrFun (congrFun (congrFun u n) s) j

def lateI4 (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : NOp :=
  if C.Nonempty then push (fun n => cif (rateTicket4 q big C n)) else fun _ => 0

theorem lateI_ok4 (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    Covers q (later4 q big C) (lateI4 q big C) := by
  unfold later4 lateI4
  split
  · exact ticketPush (fun _ _ => cif_ok _)
  intro a x y _ n _ s j
  simp

def finalRows4 (q h : ℕ) (v : Mask) (big : Bool) : Tickets :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := iLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later4 q big) (lateI4 q big) oneTicket (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      cook (basket (ceilingDepth i) C (s.late i) (later4 q big))
        (fun n => lateI4 q big (supportedAt (ceilingDepth i) C n))
        oneTicket s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem finalOk4 (q h : ℕ) (v : Mask) (big : Bool) :
    Pays q 0 (lastRow4 q h v big) (finalRows4 q h v big) := by
  have base := layerOk ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 _ _ (menuSlots (fun i => i ∈ v)) (lateI_ok4 q big)
  unfold lastRow4 finalRows4
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact base
  | some i =>
    by_cases z : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos z]
      let C := catalogue i (ceilingDepth i)
      exact cookOk (basket (ceilingDepth i) C ((program q 0).late i) (later4 q big))
        (fun n => lateI4 q big (supportedAt (ceilingDepth i) C n))
        (fun _ => lateI_ok4 q big _) (starting q) (program q 0).fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i h)
    simp only [if_neg z]
    exact base

#print axioms finalOk4
#print axioms lastEq4
end Shift
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
