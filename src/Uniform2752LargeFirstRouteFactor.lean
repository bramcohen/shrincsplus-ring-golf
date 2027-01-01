import Uniform2752LargeFirstTicketMass
import Uniform2752LargeFirstNamedMarker

/-! The coefficient for an ordinary footprint is independent of the
injection on the large and small markers, for fixed tapes and mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor Start InteriorFold.Bands.Boundary Contacts.Sieve.Large Ordering
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def footprintFee (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let p := bundle45 k v
  let w := Event.path k r
  let D := routeDates w j M xs
  if centerSet (Event.owner k r) (fun l => (v l).1) = S ∧ tapeCounts p w t ∧
      ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) then
    ∑ m ∈ plans w D j T, pickCost D K T m *
      ∑ f ∈ legalLabels q (footprint w D m), assigned k (footprint w D m) f (fun _ => 1) v
  else 0

theorem footprintFee_nonneg (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    0 ≤ footprintFee k j xs t r M S K T v := by
  unfold footprintFee
  dsimp only
  split
  · refine sum_nonneg fun m _ => mul_nonneg ?_ (sum_nonneg fun f _ => ?_)
    · exact prod_nonneg fun s _ => pricePick_nonneg _ _ _
    · unfold assigned
      split <;> norm_num
  exact le_rfl

theorem footprintFee_counts (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) (h : footprintFee k j xs t r M S K T v ≠ 0) :
    tapeCounts (bundle45 k v) (Event.path k r) t := by
  unfold footprintFee at h
  dsimp only at h
  split at h
  next ok => exact ok.2.1
  exact (h rfl).elim

theorem raw_factor (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    rawMass P k j xs t r M S K T v =
      footprintFee k j xs t r M S K T v *
        Contacts.Sieve.Small.routePrice (firstFrame k r j) (bundle45 k v) (j+1) xs
          (P.len xs) (P.need xs) := by
  unfold rawMass footprintFee
  dsimp only
  split
  next ok =>
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc,sum_mul]
    refine congrArg (_ * ·) (sum_congr rfl fun f _ => ?_)
    simp only [assigned,rawPrior,if_pos ok,ite_mul,one_mul,zero_mul]
  next bad =>
    simp only [assigned,rawPrior,if_neg bad,ite_self,sum_const_zero,mul_zero,zero_mul]

end Refresh
#print axioms Refresh.footprintFee_nonneg
#print axioms Refresh.footprintFee_counts
#print axioms Refresh.raw_factor
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
