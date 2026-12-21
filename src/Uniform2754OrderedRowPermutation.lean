import Uniform2754OrderedCensusSum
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling




namespace CensusSum
attribute [local instance] laneFinite

variable (σ : Equiv.Perm (Fin n))

theorem relabel (v : Lanes n) : census (v ∘ σ) = census v := by
  have count (l : Lane) : (∑ i,takeBit (v (σ i)=l)) = ∑ i,takeBit (v i=l) :=
    Equiv.sum_comp σ (fun i => takeBit (v i=l))
  simp only [census,Function.comp_apply,count]

def rename : Equiv.Perm (Lanes n) where
  toFun := fun v => v ∘ σ
  invFun := fun v => v ∘ σ.symm
  left_inv := by intro v; funext i; simp
  right_inv := by intro v; funext i; simp

theorem permute (ρ : Fin n → Lane → ℚ) (T : Table) :
    run n (ρ ∘ σ) T = run n ρ T := by
  rw [←score_eq,←score_eq,score,score,←Equiv.sum_comp (rename σ)]
  apply sum_congr rfl
  intro v _
  change firstCost (ρ ∘ σ) (v ∘ σ) * T (census (v ∘ σ)) = _
  rw [relabel]
  exact congrArg (fun x : ℚ => x * T (census v))
    (Equiv.prod_comp σ (fun i => ρ i (v i)))

#print axioms permute
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
