import Uniform2754ChainRepairOuterPool
import Uniform2754ChainRepairOuterCoeffs
import Uniform2754ChainRepairOuterScale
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
variable {q j : ℕ} {I K : Type} (S : Finset I) (L : I → Instance n j)
variable [DecidableEq K] (p : I → K) (T : Finset K)
def fiber (v : K) := S.filter (fun i => p i=v)

theorem collect (sub : ∀ i∈S,p i∈T) {c : ℚ} (hc : 1 ≤ c) (Z : Scale)
    (b : ℕ) (a : K → Shape) (A : K → ℚ)
    (e : ∀ v∈T,agrees (fiber S p v) L (a v))
    {o x : ℚ} (ho : 0 ≤ o) (ha : ∀ v∈T,0 ≤ A v) (hx : 0 ≤ x)
    (nz : 0<x^b)
    (u : ∀ v∈T,budget (fiber S p v) L (a v) (A v) o) :
    inputs S L c Z b  ≤ 
    (∑ v∈T,A v * upper (a v) c o x (read Z b)) / x^b := by
  rw [inputs,←sum_fiberwise_of_maps_to sub,sum_div]
  exact sum_le_sum fun v h => (transform _ _ (e v h) hc ho (ha v h) hx Z b nz (u v h)).trans
    (le_of_eq (mul_div_assoc _ _ _).symm)

theorem dot {B m : ℕ} {p c : ℚ} (hc : 1 ≤ c) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (h : ∀ i∈S,loose (B/4) (L i).d.Q) (g : ∀ i∈S,∀ a,loose (B/4) ((L i).d.A a))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1  ≤  m) (stop : m ≤ B) (cut : j+12 ≤ B)
    {W : ℕ → ℚ} (offer : ∀ b ≤ n,b≠1 → inputs S L c Z b ≤ W b)
    (q : ℕ) (tier : n ≤ q) (pos : ∀ i ≤ q,i≠1 → 0 ≤ W i) :
    value S L c  ≤  ∑ r∈range (q+1),
      coefficient (Coins.Integers.census v) (j+12) B m p q r * W r := by
  refine (projected S L hc cert lo hi h g Z zero route start stop cut offer).trans ?_
  rw [←transpose]
  exact widen _ _ _ (pathNN route) _ (fun i => by
    unfold Coins.Integers.census Coins.Integers.norm;positivity) W pos tier
#print axioms collect
#print axioms dot
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

