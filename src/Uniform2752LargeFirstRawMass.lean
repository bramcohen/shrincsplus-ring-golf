import Uniform2752LargeFirstPaidJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor Start InteriorFold.Bands.Boundary Contacts.Sieve.Large Ordering
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def rawPrior (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let p := bundle45 k v
  if centerSet (Event.owner k r) (fun l => (v l).1) = S ∧ tapeCounts p (Event.path k r) t ∧
      ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) then
    Contacts.Sieve.Small.routePrice (firstFrame k r j) p (j+1) xs (P.len xs) (P.need xs)
  else 0

def rawMass (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  ∑ m ∈ plans w D j T, pickCost D K T m *
    ∑ f ∈ legalLabels q (footprint w D m),
      assigned k (footprint w D m) f (rawPrior P k j xs t r M S) v

theorem mass_factor (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    oneMass P k j xs t r M S K T v =
      maskRate (bundle45 k v) (Event.path k r) M * rawMass P k j xs t r M S K T v := by
  have fact : onePrior P k j xs t r M S v =
      maskRate (bundle45 k v) (Event.path k r) M * rawPrior P k j xs t r M S v := by
    unfold onePrior routeWeight rawPrior
    simp only [mul_ite,mul_zero]
  unfold oneMass rawMass
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_left_comm (maskRate _ _ M)]
  apply congrArg (_ * ·)
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold assigned
  rw [fact,mul_ite,mul_zero]

theorem raw_average (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    (∑ M, oneMass P k j xs t r M S K T v) =
      avg (fun u => rawMass P k j xs t r (tapeMask (bundle45 k v) (Event.path k r) u) S K T v) := by
  simp only [mass_factor,maskRate]
  exact law_average (tapeMask (bundle45 k v) (Event.path k r))
    (fun M => rawMass P k j xs t r M S K T v)

end Refresh
#print axioms Refresh.mass_factor
#print axioms Refresh.raw_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
