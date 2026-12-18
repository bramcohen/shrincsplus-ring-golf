import Uniform2754ChainRepairGapRarePath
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


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

theorem residualZero (lo : 29 ≤ n) (hi : n ≤ 73) {R : ℕ}
    (short : Wave.residual n (firstU n) (j+12) d.w.depth R < R) :
    d.residualPrice R ≤ 0 := by
  refine le_of_eq (sum_eq_zero fun a _ => ?_)
  have hx (x : Ticket) : probability (d.residualRun R a x) = 0 := by
    have no (z : Bucket n) : ¬ d.residualRun R a x z :=
      fun q => noFree lo hi (by omega) (d.gapRoot q.1) d.w.inside d.w.time d.w.space short a q.2
    simp [probability,avg,Masks.ind,no]
  simp [hx,avg]

def localPrice (n j l : ℕ) (S : Finset Spot) (x : ℚ) : Prop :=
  Route n (j+1) 44 x ∨ ∃ (B m : ℕ) (p : ℚ) (Z : Scale) (v : ℕ → ℕ),
    Projected n B v ∧ (∀ r,Z.V r 0=0) ∧ Route n (j+1) m p ∧
    j+1 ≤ m ∧ m ≤ B ∧ j+12 ≤ B ∧ l ≤ B/4 ∧
    x=totalCensus n (j+12) B m p Z S (Coins.Integers.census v)

theorem localPriceBound (lo : 29 ≤ n) (hi : n ≤ 73) {S : Finset Spot}
    (sub : S⊆slotsHere d.w.width d.w.depth) {l : ℕ} {u : ℚ} (e : localPrice n j l S u)
    (fresh : ∀ b, l ≤ b → loose b d.Q ∧ ∀ a,loose b (d.A a)) :
    avg (fun x => probability (d.permit S x)) ≤ d.mass S * u := by
  rcases e with path|⟨B,m,p,Z,v,cert,zero,route,h,g,k,t,rfl⟩
  · exact d.basic lo hi sub path
  exact d.pooledPrice cert lo hi sub (fresh _ t).1 (fresh _ t).2 Z zero route h g k
#print axioms localPriceBound
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

