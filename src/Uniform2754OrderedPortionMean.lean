import Uniform2754OrderedPortionSupply
import Uniform2754OrderedExtraCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



variable {h : ℕ}




open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional (continuation)
open Continuing (tickets)
variable {U : Fin n → Finset (Core k)}

def pieceBill (k : Fin 3) (x : Ticket) (p : Fin 44) (g B : ℕ) (a : Fin n)
    (v : Option (Fin n) → Ticket) :=
  avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future (4*B) (Event.path k x)
    (fun j => ticketRoles k x p g a j (v j)))

theorem pieceNN (a : Fin n) (v : Option (Fin n) → Ticket) :
    0 ≤ pieceBill k x p g B a v := by
  unfold pieceBill Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future avg
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  unfold Masks.ind
  split <;> norm_num

def pieceMean (U : Fin n → Finset (Core k)) (x : Ticket) (p : Fin 44)
    (g B h i : ℕ) (a : Fin n) :=
  _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean
    (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extra (portion k x p g h i (onCore k (U a))) (tickets U))
    (pieceBill k x p g B a)

theorem continuationPieces (a : Fin n) (stop : pattern p.val g (len g g) x)
    (ex : Exposed k (p.val+1+g) (onCore k (U a)))
    (short : h ≤ 3) (hi : p.val+1+g+h ≤ 44) :
    continuation p B U a g x ≤
      ∑ i∈Iic h,(1/(2:ℚ)^depth h i) * pieceMean U x p g B h i a := by
  have pad : padSet (tickets U) a = _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extra (tickets U a) (tickets U) := by
    funext j
    cases j <;> rfl
  rw [continuation,pad]
  refine _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extraCover (Iic h) (tickets U a)
    (fun i => portion k x p g h i (onCore k (U a))) (tickets U) (pieceBill k x p g B a)
    (pieceNN a) (fun i => 1/(2:ℚ)^depth h i) (fun _ _ => by positivity)
    (fun y hy => portionCover stop y hy) ?_
  intro i _
  rw [←mul_div_assoc,mul_one]
  exact portionCost stop ex short hi
#print axioms continuationPieces
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
