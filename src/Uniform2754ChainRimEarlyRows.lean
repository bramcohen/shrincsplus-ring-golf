import Uniform2754ChainRimLateRows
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




def baseLayer (q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) : Cube :=
  layer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (program q d).early (program q d).fuel7 (earlyOp q big) zeroCube (earlySlots m d [0,1,2,3])

def call (q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) : Cube :=
  let rule := (program q d).first
  initialOp q big d far
    (bake (stamps rule (stampOp q big d far)) (baseLayer q d m big) (program q d).depth 254 k)

def earlyRow (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2)
  call q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  call q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)


theorem callGen (q : ℕ) (d : Fin 4) (big far : Bool) (k n j : ℕ) (J due : Fin 4 → ℕ)
    (rule : Rules) (l : List (Fin 4)) (u a : ℕ) (R : ℕ → ℕ → Move) :
    scList R a 254 k (fun z => stackList J due rule u l
      (fun v => rawFirst q big (v,input d far z v) n j)) =
    (initialOp q big d far)
      (bake (stamps R (stampOp q big d far))
        (layer J due rule u (earlyOp q big) zeroCube l) a 254 k) n 0 j := by
  let Q := stackList J due rule u l
  let S := scList R a 254 k
  let B := fun v => stack (earlyOp q big) v zeroCube
  let E := initialOp q big d far
  let A := fun z => stack (stampOp q big d far) z
  let L := layer J due rule u (earlyOp q big) zeroCube l
  have h (z) : atLeaves Q (fun v => E (A z (B v))) = E (A z L) := by
    have hQ : FiniteQuote Q := FiniteQuote.stack J due rule u l
    have eq : atLeaves Q B = L := stackLeaves J due rule u (earlyOp q big) zeroCube l
    rw [leavesComm hQ (fun v => A z (B v)) E,leavesComm hQ B (A z),eq]
  have e : atLeaves S (fun z => atLeaves Q (fun v => E (A z (B v)))) =
      E (bake (stamps R (stampOp q big d far)) L a 254 k) := by
    simp_rw [h]
    have hS : FiniteQuote S := FiniteQuote.score R a 254 k
    rw [leavesComm hS (fun z => A z L) E]
    exact congrArg E (buildScore R (stampOp q big d far) L a 254 k)
  simp_rw [wrapInput]
  exact congrFun (congrFun (congrFun e n) 0) j
theorem earlyEq (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) (n j : ℕ) :
    earlyInput q d count m (fun x => rawFirst q big x n j) =
      earlyRow q d count m big n 0 j := by
  unfold earlyInput earlyQuote earlyRow
  dsimp only [Pi.add_apply]
  unfold call baseLayer
  rw [callGen,callGen]

structure Receipts (B : Raw) : Prop where
  initial : ∀ q,3 ≤ q → q ≤ 28 → ∀ d,∀ count ≤ q,∀ m ∈ Bands.first d,∀ big,∀ l ≤ q,∀ j ≤ l,
    |earlyRow q d count m big l 0 j| ≤ B.F q d count m big l j
  terminal : ∀ q,3 ≤ q → q ≤ 28 → ∀ v,∀ n ≤ min 11 q,(¬isolated v → n=0) →
      ∀ big,∀ s ≤ q,∀ e ≤ q,∀ j ≤ e,
    |lastRow q n v big e s j| ≤ B.G q n v big s e j

theorem Receipts.verified {B : Raw} (h : Receipts B) : B.expand.Ready := by
  apply Raw.ready
  constructor
  · intro q lo hi d count hq m hm big l hl j hj
    rw [earlyEq]
    exact h.initial q lo hi d count hq m hm big l hl j hj
  intro q lo hi v n hn z big s hs e he j hj
  rw [lastEq]
  exact h.terminal q lo hi v n hn z big s hs e he j hj

