import Uniform2754ChainRepairSixPrice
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


namespace Coins

namespace Fees
attribute [local irreducible] lines active

def part (s : ℕ) (d : Fin 4) (g t i : ℕ) (p : Choice) :=
  if g≤gap s d p then single (pay s d g p) t i else
    ∑ q∈active s d,pair (pay s d g p) (pay s d (g-gap s d p) q) t i

def limit (s : ℕ) (d : Fin 4) (g t i : ℕ) :=
  if g=0 then (if t=0 ∧ i=0 then scale else 0)
  else single (initialPay s d) t i + ∑ p∈active s d,part s d g t i p

theorem extrasBound (s : ℕ) (d : Fin 4) (g t i : ℕ) (p : Choice) :
    extras s d g (item s (Wide.Repair.cut s d) g t i) p ≤ (part s d g t i p:ℚ)/scale := by
  unfold part extras
  split
  · exact singleQuote (payOK s d g p)
  rw [Nat.cast_sum,sum_div]
  refine sum_le_sum fun q _ => ?_
  have h : (issue d p).j≠0 := by simp [issue,token];split <;> omega
  exact twoQuote (payOK s d g p) (payOK s d (g-gap s d p) q) h

theorem costLe (s : ℕ) (d : Fin 4) (g t i : ℕ) :
    localCost s d g t i ≤ (limit s d g t i:ℚ)/scale := by
  let J := Wide.Repair.cut s d
  have l (x : List Wide.Ticket) : 0≤ item s J g t i x := by
    unfold item
    split
    · exact mul_nonneg (tariffPos ..) (evolvePos _ _ (unitNN _))
    exact le_rfl
  refine le_trans (enlarge s d g _ l) ?_
  rw [full,limit]
  split
  · have p : (scale:ℚ)≠0 := by norm_num [scale,resolution,tick]
    by_cases a : t=0 <;> by_cases b : i=0 <;>
      simp [item,evolve,tariffRow,unit,a,b,Ne.symm,p]
  rename_i ne
  simp only [ne,if_false,Nat.cast_add,Nat.cast_sum,add_div,sum_div]
  exact add_le_add (singleQuote (initialOK s d g))
    (sum_le_sum fun p _ => extrasBound s d g t i p)

def simpleRates (s q z : ℕ) : Rates :=
  fun d a t i => (limit s d (Wide.Repair.quota s q z d a) t i:ℚ)/scale
theorem simpleValid (n s q z : ℕ) :
    Valid n s q z (simpleRates s q z) :=
  fun d a _ t _ i _ => costLe s d _ t i
#print axioms simpleValid
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

