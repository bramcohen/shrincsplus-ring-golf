import Uniform2754OrderedNearRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional

def mean {I X : Type} [Fintype I] [DecidableEq I] (U : I → Finset X) (F : (I → X) → ℚ) :=
  (∑ a ∈ Fintype.piFinset U, F a) / (Fintype.piFinset U).card

theorem padded {I X : Type} [Fintype I] [DecidableEq I] (U : I → Finset X) (i : I) :
    ((Fintype.piFinset (padSet U i)).card : ℚ) =
      (Fintype.piFinset U).card * ((U i).card:ℚ) := by
  have h := padSum U i id (fun _ t => t) (fun _ => rfl) (fun _ => 1)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] using h.symm

theorem scale {I X : Type} [Fintype I] [DecidableEq I]
    (U : I → Finset X) (i : I) (F : (Option I → X) → ℚ) :
    (∑ a ∈ Fintype.piFinset (padSet U i), F a) / ((U i).card:ℚ) =
      (Fintype.piFinset U).card * mean (padSet U i) F := by
  rw [mean,padded]
  by_cases h : (Fintype.piFinset U).card = 0
  · have e : (Fintype.piFinset (padSet U i)).card = 0 := by
      exact_mod_cast (show ((Fintype.piFinset (padSet U i)).card : ℚ) = 0 by
        rw [padded,h,Nat.cast_zero,zero_mul])
    rw [card_eq_zero.mp e,sum_empty,zero_div,h,Nat.cast_zero,zero_mul]
  have ne : ((Fintype.piFinset U).card:ℚ) ≠ 0 := by exact_mod_cast h
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  generalize (∑ a ∈ Fintype.piFinset (padSet U i), F a) = R
  calc
    _ = ((Fintype.piFinset U).card:ℚ) * ((Fintype.piFinset U).card:ℚ)⁻¹ *
        (R * ((U i).card:ℚ)⁻¹) := by rw [mul_inv_cancel₀ ne,one_mul]
    _ = _ := by ring

def mass (U : Fin n → Finset (Core k)) :=
  ((Fintype.piFinset U).card:ℚ) / Fintype.card (Fin n → Core k)

theorem ticketMass (U : Fin n → Finset (Core k)) :
    ((Fintype.piFinset (tickets U)).card:ℚ) / Fintype.card (Bucket n) = mass U := by
  simpa only [mass,sum_const,nsmul_eq_mul,mul_one] using (ticketSum U (fun _ => 1)).symm

theorem normalize (U : Fin n → Finset (Core k)) (i : Fin n) (p : Fin 44) (e : ℕ) :
    splitPrice k x p e B (tickets U) i = mass U *
      mean (padSet (tickets U) i) (fun a => avg (future (4*B) (Event.path k x)
        (fun j => ticketRoles k x p e i j (a j)))) := by
  rw [splitPrice,scale,←ticketMass,div_mul_eq_mul_div]
#print axioms normalize
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
