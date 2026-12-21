import Uniform2754OrderedPortionPrice
import Uniform2754OrderedQuoted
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



def portionTotal (h : ℕ) (R : ℕ → ℚ) :=
  ∑ i∈Iic h,(1/(2:ℚ)^depth h i) * R i

theorem shortPrice (e : Option (Fin n) ≃ Fin (n+1))
    (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U a)))
    (stop : pattern p.val g (len g g) x)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : g+h ≤ 3) (time : 4*B=p.val+1+g+h)
    (R : ℕ → ℚ) (nn : ∀ i ≤ h,0 ≤ R i)
    (cert : ∀ i ≤ h,(portion k x p g h i (onCore k (U a))).Nonempty →
      ∃ (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ),
      accept none = portionAccept h i ∧ ρ none = portionFee h i ∧
      (accept (some a) = fun b => b=false) ∧
      ρ (some a) = laneFee p.val (4*B) (g+1) 10 ∧
      (∀ j,j≠a → Grouped (Event.path k x) (4*B) 0 0
        (Event.path k) (tickets U j) (accept (some j)) (ρ (some j))) ∧
      Quoted (4*B) (accept ∘ e.symm) (ρ ∘ e.symm) (R i)) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g g x ≤ portionTotal h R := by
  rw [_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate,if_pos (show _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.cutDepth p g ≤ g from min_le_left _ _)]
  refine le_trans (continuationPieces (h:=h) a stop free (by omega) (by omega)) ?_
  apply sum_le_sum
  intro i mem
  have le := mem_Iic.mp mem
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases part : (portion k x p g h i (onCore k (U a))).Nonempty
  · obtain ⟨accept,ρ,liveFlag,rate,cold,fee,helpers,quoted⟩ := cert i le part
    exact quoted.plain (e none) (portionPrice e one a free lo hi short time le part
      accept ρ liveFlag rate cold fee helpers)
  have empty : Fintype.piFinset (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extra
      (portion k x p g h i (onCore k (U a))) (tickets U)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun v hv => part ⟨v none,Fintype.mem_piFinset.mp hv none⟩
  rw [pieceMean,_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean,empty,sum_empty,zero_div]
  exact nn i le
#print axioms shortPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
