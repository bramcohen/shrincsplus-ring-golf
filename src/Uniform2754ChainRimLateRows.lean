import Uniform2754ChainRimBake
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


def layer (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (x : Cube) : List (Fin 4) → Cube
  | [] => x
  | i::l => bake (basket (J i) (catalogue i (J i)) (rule i) M)
    (layer J due rule n M x l) n (Draws.ceiling (J i) (catalogue i (J i))) (due i)

theorem stackLeaves (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (x : Cube) (l : List (Fin 4)) :
    atLeaves (stackList J due rule n l) (fun a => stack M a x) =
      layer J due rule n M x l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let tickets := stList (J i) (catalogue i (J i)) (rule i) n
      (Draws.ceiling (J i) (catalogue i (J i))) (due i)
    change atLeaves tickets (fun a =>
      atLeaves (stackList J due rule n l) (fun b => stack M (a++b) x)) = _
    have z (a : Cards) :
        atLeaves (stackList J due rule n l) (fun b => stack M (a++b) x) =
          stack M a (layer J due rule n M x l) := by
      simp_rw [stackJoin]
      rw [←ih]
      exact leavesComm (FiniteQuote.stack ..) (fun b => stack M b x) (stack M a)
    simp_rw [z]
    exact buildBasket (J i) (catalogue i (J i)) (rule i) M _ _ _ _

def zeroCube : Cube := singletonRow 0 True (duplex [])

def later (q : ℕ) (big : Bool) (a : Finset Wide.Ticket) : Op :=
  if a.Nonempty then op (rateTicket q big a) else 0

theorem backStack (q : ℕ) (big : Bool) (v : Cards) :
    back q big v = stack (later q big) v zeroCube := by
  induction v with
  | nil =>
    change singletonRow 0 (availableCards []) _ = zeroCube
    rw [show availableCards [] = True by simp [availableCards]]
    rfl
  | cons a v ih =>
    rw [backCons,ih,stack,LinearMap.comp_apply,later]
    split <;> rfl

def menuSlots (v : Fin 4 → Prop) := ([0,1,2,3] : List (Fin 4)).filter (fun i => decide (v i))

def lastRow (q h : ℕ) (v : Mask) (big : Bool) : Cube :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := layer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) zeroCube (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      bake (basket (ceilingDepth i) (catalogue i (ceilingDepth i)) (s.late i) (later q big))
        zeroCube s.fuel8 (Draws.ceiling (ceilingDepth i) (catalogue i (ceilingDepth i)))
        (floorDue q z i h)
    else tail
  | none => tail

theorem lastEq (q h : ℕ) (v : Mask) (big : Bool) (s n j : ℕ) :
    lateQuote q q h v (program q 0) (fun x => rawLast q big s x n j) =
    lastRow q h v big n s j := by
  unfold lateQuote rawLast
  simp_rw [←backEq,backStack]
  have u : atLeaves (fine q (Ordinary2754.cap q) q h (fun i => i ∈ v)
      (program q 0).late (program q 0).fuel8) (fun x => stack (later q big) x zeroCube) =
      lastRow q h v big := by
    unfold fine lastRow
    dsimp only
    cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
    | none => exact stackLeaves ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q) (program q 0).late (program q 0).fuel8 (later q big) zeroCube (menuSlots (fun i => i ∈ v))
    | some i =>
      by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
      · simp only [if_pos h]; exact buildBasket ..
      simp only [if_neg h]; exact stackLeaves ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q) (program q 0).late (program q 0).fuel8 (later q big) zeroCube (menuSlots (fun i => i ∈ v))
  exact congrFun (congrFun (congrFun u n) s) j
abbrev Weight := Bool → ℚ

def firstOp (q : ℕ) (big : Bool) (f : Weight) :=
  op (fun _ => (padded (if big then bigReserve q else 170) f,(0,0)))

def earlyOp (q : ℕ) (big : Bool) (a : Finset Wide.Ticket) : Op :=
  if a.Nonempty then firstOp q big (menu a earlyUnit) else 0

def firstCube (q : ℕ) (big : Bool) (a : List Weight) :=
  singletonRow a.length True (fun s j => if s=0 then
    Assignment.coeff (a.map (padded (if big then bigReserve q else 170))) j else 0)

theorem cubeNil (q : ℕ) (big : Bool) : firstCube q big [] = zeroCube := by
  unfold firstCube zeroCube
  congr 1
  funext s j
  by_cases h : s=0 <;> simp [duplex,Assignment.coeff,h]

theorem cubeCons (q : ℕ) (big : Bool) (a : List Weight) (f : Weight) :
    firstCube q big (f::a) = firstOp q big f (firstCube q big a) := by
  unfold firstCube firstOp op
  simp only [LinearMap.coe_mk,AddHom.coe_mk,addSingleton,List.length_cons,List.map_cons]
  congr 1
  funext s j
  by_cases h : s=0 <;> simp [addTerm,advance,h,Assignment.coeff]

theorem wrapCards (q : ℕ) (big : Bool) (a : Cards) :
    (if availableCards a then firstCube q big (a.map (fun C => menu C earlyUnit)) else 0) =
      stack (earlyOp q big) a zeroCube := by
  induction a with
  | nil => simp [availableCards,stack,cubeNil]
  | cons x a ih =>
    have e : availableCards (x::a) ↔ x.Nonempty ∧ availableCards a := by simp [availableCards]
    rw [stack,LinearMap.comp_apply,←ih,List.map_cons,cubeCons]
    by_cases ex : x.Nonempty <;> by_cases ey : availableCards a <;>
      simp [earlyOp,e,ex,ey]

def stampOp (q : ℕ) (big : Bool) (d : Fin 4) (far : Bool) :=
  fun i => firstOp q big (firstMenu d far i)

theorem wrapScores (q : ℕ) (big : Bool) (d : Fin 4) (far : Bool) (z : List ℕ) (a : Cards) :
    (if availableCards a then firstCube q big
      (z.map (firstMenu d far) ++ a.map (fun C => menu C earlyUnit)) else 0) =
    stack (stampOp q big d far) z (stack (earlyOp q big) a zeroCube) := by
  induction z with
  | nil => exact wrapCards q big a
  | cons i z ih =>
    rw [stack,LinearMap.comp_apply,←ih,List.map_cons,List.cons_append,cubeCons]
    split
    · rfl
    rw [map_zero]

def initialOp (q : ℕ) (big : Bool) (d : Fin 4) (shift : Bool) : Op :=
  if shift then firstOp q big (anchor d) else LinearMap.id

theorem wrapInput (q : ℕ) (big : Bool) (d : Fin 4) (far : Bool) (z : List ℕ)
    (a : Cards) (n j : ℕ) :
    rawFirst q big (a,input d far z a) n j =
      initialOp q big d far (stack (stampOp q big d far) z
        (stack (earlyOp q big) a zeroCube)) n 0 j := by
  have e : (if availableCards a then firstCube q big (input d far z a) else 0) =
      initialOp q big d far (stack (stampOp q big d far) z
        (stack (earlyOp q big) a zeroCube)) := by
    rw [←wrapScores]
    cases far
    · rfl
    simp only [input,initialOp,if_true,List.cons_append,cubeCons]
    split
    · rfl
    rw [map_zero]
  rw [←e]
  by_cases h : availableCards a <;> by_cases y : (input d far z a).length=n <;>
    simp [h,y,firstCube,singletonRow,rawFirst,selectRow]

