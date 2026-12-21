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

local instance laneFinite : Fintype Lane :=
  ⟨{.centered,.a,.b,.c,.d,.none},by intro l;cases l <;> simp⟩

def increment (l : Lane) (c : Census) : Census :=
  ⟨takeBit (l=.centered)+c.centers,takeBit (l=.a)+c.a,takeBit (l=.b)+c.b,
    takeBit (l=.c)+c.c,takeBit (l=.d)+c.d⟩

theorem splitCount (l : Lane) (v : Lanes n) :
    census (Fin.cons l v : Lanes (n+1)) = increment l (census v) := by
  simp only [census,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,increment]

def advance (row : Lane → ℚ) (T : Table) : Table :=
  fun c => ∑ l,row l * T (increment l c)

def score (ρ : Fin n → Lane → ℚ) (T : Table) :=
  ∑ v : Lanes n,firstCost ρ v * T (census v)

theorem peel (ρ : Fin (n+1) → Lane → ℚ) (T : Table) :
    score ρ T = score (fun i : Fin n => ρ i.succ) (advance (ρ 0) T) := by
  unfold score
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Lane)).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [advance,mul_sum]
  apply sum_congr rfl
  intro l _
  change firstCost ρ (Fin.cons l v) * T (census (Fin.cons l v : Lanes (n+1))) = _
  rw [splitCount]
  simp only [firstCost,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

def run : (n : ℕ) → (Fin n → Lane → ℚ) → Table → ℚ
  | 0,_,T => T ⟨0,0,0,0,0⟩
  | n+1,ρ,T => run n (fun i => ρ i.succ) (advance (ρ 0) T)

theorem score_eq (ρ : Fin n → Lane → ℚ) (T : Table) : score ρ T = run n ρ T := by
  induction n generalizing T with
  | zero => simp [score,run,census,firstCost]
  | succ n ih => rw [peel,run,ih]
#print axioms score_eq
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
