import Uniform2754OrderedContinuingPacket
import Uniform2754OrderedPartialCost
import Uniform2754OrderedOuterSplice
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
open Continuing.PartialWord

def fundedPrice (k : Fin 3) (x : Ticket) (p : Fin 44) (e B cert : ℕ) (q : Ranks (Fin n))
    (U : Fin n → Finset Ticket) (i : Fin n) :=
  ((∑ a ∈ Fintype.piFinset (padSet U i), Outer.priced p.val B n cert (Event.path k x)
    (fun u => ticketRoles k x p e i u (a u)) (duplicate i q)) / (U i).card) /
      (Fintype.card (Bucket n) : ℚ)

theorem fundedPin (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (ha : Closed (routeOf k) (A (f i)) d) (lo : d ≤ j+1+(g.get i).1)
    (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x))
    (hi : j+1+(g.get i).1 < 44) (edge : (g.get i).2 = size (g.get i).1)
    {cert : ℕ} (valid : Wave.valid n cert) (short : 4*B ≤ j+4) (top : 4*B ≤ 36)
    (early : (g.get i).1 ≤ 8) :
    PartialWord.atTicket (j+1) B s k x (pinSets j z A g f) ≤
      fundedPrice k x ⟨j,by omega⟩ (g.get i).1 B cert s (tickets (pinSets j z A g f)) (f i) := by
  let U := tickets (pinSets j z A g f)
  let p : Fin 44 := ⟨j,by omega⟩
  unfold PartialWord.atTicket fundedPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases empty : (U (f i)).card = 0
  · have none : Fintype.piFinset U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a h
      have u := Fintype.mem_piFinset.mp h (f i)
      rw [card_eq_zero.mp empty] at u
      exact notMem_empty _ u
    unfold U at none empty
    rw [none,sum_empty,empty,Nat.cast_zero,div_zero]
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero empty :
    (0:ℚ) < (U (f i)).card)).mpr
  exact Outer.spliceFunded (B:=B) (p:=p) (g:=(g.get i).1) s (f i) U rfl
    (openPin (z:=z) f i ha lo hi.le) short top (Fintype.card_fin n).le valid early hi (startPin f i pre hi.le edge)
#print axioms fundedPin
end
end Uniform2754.PriceBridge.OrderedReserve
