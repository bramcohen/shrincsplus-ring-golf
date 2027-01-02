import Uniform2752LargeFirstPaidJoint
import Uniform2752LargeFirstAgeBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks

theorem position_joint {I L V U : Type} [Fintype L] [Fintype V] [Fintype U]
    {h : ℕ} (D : Finset I) (s : V → L → Site) (x : Site) (d : Fin h → Shift)
    (F : I → V → U → ℚ) :
    (∑ i ∈ D, positionMass s x d (fun v => avg (F i v))) =
      ∑ g : Fin h → L, avg (fun z : V × U =>
        if positioned (s z.1) x g d then ∑ i ∈ D, F i z.1 z.2 else 0) := by
  rw [← position_sum s x d D (fun i v => avg (F i v))]
  unfold positionMass
  refine sum_congr rfl fun g _ => ?_
  rw [← avg_pair]
  refine congrArg avg (funext fun v => ?_)
  by_cases hg : positioned (s v) x g d
  · simp only [if_pos hg,avg,← sum_div]
    rw [sum_comm]
  simp [hg,avg]

end UnionLaw
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q h : ℕ}

abbrev JointDraw (k : Fin 3) (q : ℕ) :=
  (Fin q → Tape45 (Event.width k)) × Pool (Option (Fin q)) Ranks

def jointWeight (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (r : Ticket)
    (xs : List Arc) (z : JointDraw k q) :=
  rawMass P k j xs t r (tapeMask (bundle45 k z.1) (Event.path k r) z.2) S K T z.1

theorem age_joint (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (a : ℕ) (r : Ticket) :
    Front.ageBill D nearTag (routeAt P k j t S K T δ) a r =
      ∑ g : Fin h → Fin q, avg (fun z : JointDraw k q =>
        if positioned (relSites k (r,z.1)) 0 g δ then
          ∑ xs ∈ D with nearTag xs = a, jointWeight P k j t S K T r xs z else 0) := by
  unfold Front.ageBill routeAt
  simp only [raw_average]
  exact position_joint _ (fun v => relSites k (r,v)) 0 δ
    (fun xs v u => jointWeight P k j t S K T r xs (v,u))

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
