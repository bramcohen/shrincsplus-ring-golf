import Uniform2754ChainRepairOuterCore
import Uniform2754ChainRepairFourScope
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


namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)
theorem projected {m : ℕ} {p c : ℚ} (hc : 1 ≤ c) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (h : ∀ i∈S,loose (B/4) (L i).d.Q) (g : ∀ i∈S,∀ a,loose (B/4) ((L i).d.A a))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1  ≤  m) (stop : m ≤ B) (cut : j+12 ≤ B)
    {W : ℕ → ℚ} (offer : ∀ b ≤ n,b≠1 → inputs S L c Z b ≤ W b) :
    value S L c  ≤  linear (Coins.Integers.census v) (j+12) B m p n W := by
  refine le_trans ?_ (monotone _ _ _ (pathNN route) _ (fun i => by
    unfold Coins.Integers.census Coins.Integers.norm;positivity) offer)
  rw [←identity]
  exact sum_le_sum fun i e => mul_le_mul_of_nonneg_left ((L i).d.suffixPrice hc cert
    lo hi (h i e) (g i e) Z zero route start stop cut) (L i).nn

theorem direct {p c : ℚ} (hc : 1 ≤ c) (lo : 29 ≤ n) (hi : n ≤ 73)
    (Z : Scale) (route : Route n (j+1) 44 p)
    {w : ℚ} (offer : inputs S L c Z 0 ≤ w) :
    value S L c  ≤  p*w := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left offer (pathNN route))
  rw [inputs,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((L i).d.firstPrice hc lo hi route) (L i).nn
#print axioms projected
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

