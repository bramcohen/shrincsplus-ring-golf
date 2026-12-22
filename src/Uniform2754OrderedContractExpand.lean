import Uniform2754OrderedDivided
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

open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

def bump (k : ℕ) (c : Census) : Census :=
  ⟨k+c.centers,c.a,c.b,c.c,c.d⟩

theorem bump_add (i k : ℕ) (c : Census) :
    bump i (bump k c) = bump (k+i) c := by
  simp only [bump]
  congr 1
  omega

theorem center_pow (k : ℕ) (T : Table) (c : Census) :
    (single .centered ^ k) T c = T (bump k c) := by
  induction k generalizing c with
  | zero => simp [bump]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,single_apply,ih]
    have e : increment .centered c = bump 1 c := by simp [increment,bump,takeBit]
    rw [e,bump_add,Nat.add_comm 1]

theorem diagonals (d : ℕ) (v : ℕ → ℕ → ℚ) :
    (∑ k ∈ range (d+1), ∑ i ∈ range (d-k+1),v k i) =
      ∑ r ∈ range (d+1), ∑ i ∈ range (r+1),v (r-i) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1+x.2,x.2⟩) (fun y _ => ⟨y.1-y.2,y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,i⟩ hi
    simp only [mem_sigma,mem_range] at hi ⊢
    omega
  · rintro ⟨r,i⟩ hi
    simp only [mem_sigma,mem_range] at hi ⊢
    omega
  · rintro ⟨k,i⟩ _
    simp
  · rintro ⟨r,i⟩ hi
    simp only [mem_sigma,mem_range] at hi
    simp [Nat.sub_add_cancel (show i ≤ r by omega)]
  · rintro ⟨k,i⟩ _
    simp

def expanded (P : ℕ → ℕ → ℚ) (k f : ℕ) :=
  ∑ i ∈ range (k+1), P (k-i) (f+i) / i.factorial

/-- Regroup by the final number of centers at fixed total demand d. -/
theorem expanded_eq (T : Table) (c : Census) (P : ℕ → ℕ → ℚ) (d : ℕ) :
    (∑ k ∈ range (d+1), P k (d-k) * ((free ^ (d-k)) T (bump k c) / (d-k).factorial)) =
      ∑ r ∈ range (d+1), expanded P r (d-r) *
        ((ordinary ^ (d-r)) T (bump r c) / (d-r).factorial) := by
  simp only [divided,mul_sum,Module.End.mul_apply,center_pow,bump_add]
  rw [diagonals]
  refine sum_congr rfl fun r hr => ?_
  rw [expanded,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hr hi
  rw [show d-(r-i) = d-r+i by omega,Nat.add_sub_cancel,
    Nat.sub_add_cancel (show i ≤ r by omega)]
  ring

#print axioms expanded_eq
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
