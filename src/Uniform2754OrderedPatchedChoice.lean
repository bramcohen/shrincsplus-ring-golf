import Uniform2754OrderedPatchedBill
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


def original (B : ℕ) (U : Fin n → Finset (Core k)) (x : Ticket) :=
  mean (tickets U) (fun a => avg (future (4*B) (Event.path k x) (Event.path k ∘ a)))

theorem originalPrice (B : ℕ) (U : Fin n → Finset (Core k)) (x : Ticket) :
    atTicket (4*B) k x U = mass U * original B U x := by
  rw [←ticketMass,original,mean,atTicket]
  by_cases empty : (Fintype.piFinset (tickets U)).card = 0
  · simp only [card_eq_zero.mp empty,sum_empty,zero_div,mul_zero]
  have ne : ((Fintype.piFinset (tickets U)).card:ℚ) ≠ 0 := by exact_mod_cast empty
  generalize (∑ a ∈ Fintype.piFinset (tickets U), avg (future (4*B) (Event.path k x) (Event.path k ∘ a))) = R
  rw [div_mul_eq_mul_div,←mul_div_assoc,mul_comm _ R,mul_div_cancel_right₀ _ ne]

/-- Keep the actual owner until a departure before 36. A survivor to
    the terminal block uses the two-role transfer even if it departs later. -/
def cutDepth (p : Fin 44) (e : ℕ) := min e (36-(p.val+1))

def alternate (p : Fin 44) (B : ℕ) (U : Fin n → Finset (Core k)) (a : Fin n)
    (e d : ℕ) (x : Ticket) :=
  if cutDepth p e ≤ d then continuation p B U a e x else original B U x

def chosen (p : Fin 44) (B : ℕ) (U : Fin n → Finset (Core k)) (a : Fin n)
    (e : ℕ) (x : Ticket) :=
  if accepts p.val (cutDepth p e) (cutDepth p e) x then continuation p B U a e x else original B U x

theorem selected (p : Fin 44) (B : ℕ) (U : Fin n → Finset (Core k)) (a : Fin n)
    (e : ℕ) (top : p.val+1+e ≤ 44) (x : Ticket) :
    stopPrice p.val e (chosen p B U a e) x =
      ∑ d ∈ range (e+1), alternate p B U a e d (force p.val d (len e d) x) / 2^(len e d) := by
  apply sum_congr rfl
  intro d hd
  have h := Nat.le_of_lt_succ (mem_range.mp hd)
  have pat : accepts p.val e d (force p.val d (len e d) x) :=
    Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.forced _ _ _ _ (by unfold len;omega)
  have iff : accepts p.val (cutDepth p e) (cutDepth p e) (force p.val d (len e d) x) ↔
      cutDepth p e ≤ d := by
    constructor
    · intro q
      by_contra! bad
      have a := (pat d (by unfold len;unfold cutDepth at bad;omega)).mpr rfl
      exact bad.ne ((q d (by unfold len;omega)).mp a)
    intro q i hi
    unfold len at hi
    have low := min_le_left e (36-(p.val+1))
    change cutDepth p e ≤ e at low
    rw [pat i (by unfold len;omega)]
    omega
  simp only [chosen,alternate,iff]

#print axioms originalPrice
#print axioms selected
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
