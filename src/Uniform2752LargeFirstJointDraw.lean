import Uniform2752LargeFirstRawMass
import Uniform2752LargeFirstAgeBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
#print axioms UnionLaw.position_joint
#print axioms Tariff.age_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
