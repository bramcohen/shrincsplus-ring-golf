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

def input4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) :=
  earlyQuote q (count*(2^(d.val+1)-2) + μ*2^(d.val+1))
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ*2^(i.val+1))
    d m (program q d)

def baseLayer4 (μ q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) : Cube :=
  layer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ*2^(i.val+1))
    (program q d).early (program q d).fuel7 (earlyOp q big) zeroCube (earlySlots m d [0,1,2,3])

def call4 (μ q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) : Cube :=
  let rule := (program q d).first
  initialOp q big d far
    (bake (stamps rule (stampOp q big d far)) (baseLayer4 μ q d m big) (program q d).depth 254 k)

def earlyRow4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2) + μ*2^(d.val+1)
  call4 μ q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  call4 μ q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem earlyEq4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) (n j : ℕ) :
    input4 μ q d count m (fun x => rawFirst q big x n j) =
      earlyRow4 μ q d count m big n 0 j := by
  unfold input4 earlyQuote earlyRow4
  dsimp only [Pi.add_apply]
  unfold call4 baseLayer4
  rw [callGen,callGen]

def stackFees4 (μ q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) : Tickets :=
  iLayer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ*2^(i.val+1))
    (program q d).early (program q d).fuel7 (earlyOp q big) (earlyI q big)
      oneTicket (earlySlots m d [0,1,2,3])

def initialFees4 (μ q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :=
  let s := program q d
  let R := stamps s.first (stampOp q big d far)
  let V := fun i => push (advanceCost q big (firstMenu d far i))
  let T := cook R V (stackFees4 μ q d m big) s.depth 254 k
  if far then chargeN precision (push (advanceCost q big (anchor d)) T) else T

theorem callOk4 (μ q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Pays q 0 (call4 μ q d m big far k) (initialFees4 μ q d m big far k) := by
  have l : Pays q 0 (baseLayer4 μ q d m big) (stackFees4 μ q d m big) :=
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

def initialRows4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2) + μ*2^(d.val+1)
  initialFees4 μ q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  initialFees4 μ q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem initialOk4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    Pays q 0 (earlyRow4 μ q d count m big) (initialRows4 μ q d count m big) := by
  intro n hn s j
  unfold earlyRow4 initialRows4
  dsimp only [Pi.add_apply]
  exact payAdd (factorOk ..).le (callOk4 μ q d m big false _ n hn s j)
    (callOk4 μ q d m big true _ n hn s j)

#print axioms initialOk4
#print axioms earlyEq4
end Shift
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
