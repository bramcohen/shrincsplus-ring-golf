import Uniform2754OrderedMeanCover
import Uniform2754OrderedPortionMean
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


variable {J : Type} {K : Finset J} {V : J → Fin n → Finset (Core k)}
    {weight : J → ℚ} {a : Fin n}

structure Covering (U : Fin n → Finset (Core k)) (a : Fin n) (K : Finset J)
    (V : J → Fin n → Finset (Core k)) (weight : J → ℚ) : Prop where
  source : (Fintype.piFinset (tickets U)).Nonempty
  fixed : ∀ j∈K,V j a=U a
  cover : ∀ y∈Fintype.piFinset (tickets U),∃ j∈K,y∈Fintype.piFinset (tickets (V j))
  mass : ∀ j∈K,((Fintype.piFinset (tickets (V j))).card:ℚ) =
    (Fintype.piFinset (tickets U)).card * weight j

theorem Covering.original (c : Covering U a K V weight) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.original B U x ≤
      ∑ j∈K,weight j * _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.original B (V j) x := by
  refine _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.meanCover K (tickets U) (tickets ∘ V)
    (fun v => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future (4*B) (Event.path k x) (Event.path k ∘ v)))
    ?_ weight c.cover c.mass c.source
  intro v
  unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future avg
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  unfold Masks.ind
  split <;> norm_num

theorem Covering.next (c : Covering U a K V weight) :
    continuation p B U a g x ≤ ∑ j∈K,weight j * continuation p B (V j) a g x := by
  refine _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.meanCover K (padSet (tickets U) a)
    (fun j => padSet (tickets (V j)) a) (pieceBill k x p g B a) (pieceNN a)
    weight ?_ ?_ ?_
  · intro y hy
    have old := Fintype.mem_piFinset.mp hy
    have sub : (fun i => y (some i)) ∈ Fintype.piFinset (tickets U) :=
      Fintype.mem_piFinset.mpr fun i => old (some i)
    obtain ⟨j,hj,mem⟩ := c.cover _ sub
    refine ⟨j,hj,Fintype.mem_piFinset.mpr ?_⟩
    rintro (_|i)
    · simp only [padSet,tickets,c.fixed j hj]
      exact old none
    exact Fintype.mem_piFinset.mp mem i
  · intro j hj
    rw [_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.padded,_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.padded,c.mass j hj,mul_right_comm]
    simp only [tickets,c.fixed j hj]
  obtain ⟨v,hv⟩ := c.source
  refine ⟨fun i => i.elim (v a) v,Fintype.mem_piFinset.mpr ?_⟩
  rintro (_|i)
  · exact Fintype.mem_piFinset.mp hv a
  exact Fintype.mem_piFinset.mp hv i

theorem Covering.alternate (c : Covering U a K V weight) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g d x ≤
      ∑ j∈K,weight j * _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B (V j) a g d x := by
  unfold _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate
  by_cases h : _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.cutDepth p g ≤ d
  · simp only [if_pos h]
    exact c.next
  simp only [if_neg h]
  exact c.original
#print axioms Covering.alternate
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
