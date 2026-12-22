import Uniform2754OrderedStampPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

def fractions (s : ℕ) (a : Fin 4) : ℕ → List ℕ → ℚ
  | _,[] => 1
  | h,k::ks => min 1 ((capacity s a k:ℚ)/h) * fractions s a (h-capacity s a k) ks

def admission (s : ℕ) (a : Fin 4) : Hybrid.Sketch → ℚ
  | none => 1
  | some (_,_,h,_,ks) => fractions s a h ks

theorem ticketEq (s : ℕ) (a : Fin 4) (h : ℕ) (xs : Hybrid.Packet (Fin n)) :
    ticketCost s a h xs = fractions s a h (xs.map Prod.snd) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,k⟩ := x
    rw [ticketCost,List.map_cons,fractions,ih]

theorem admissionEq (s : ℕ) (a : Fin 4) (x : Hybrid.Record (Fin n)) :
    x.cost s a = admission s a (sketch x) := by
  cases x with
  | direct => rfl
  | ordered => exact ticketEq _ _ _ _

def admissions (s : ℕ) : CarrierFinite.Mask → List Hybrid.Sketch → ℚ
  | [],[] => 1
  | a::ds,y::ys => admission s a y * admissions s ds ys
  | _,_ => 0

theorem admissionsEq (s : ℕ) (m : CarrierFinite.Mask) (xs : List (Hybrid.Record (Fin n))) :
    chargeList s m xs = admissions s m (xs.map sketch) := by
  induction m generalizing xs with
  | nil => cases xs <;> rfl
  | cons a ds ih =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [chargeList,List.map_cons,admissions,admissionEq,ih]

#print axioms admissionsEq
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
