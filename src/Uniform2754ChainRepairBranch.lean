import Uniform2754ChainRepairRefill
import Uniform2754ChainRepairWindowed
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
variable {v : DrawRanks n} {t : Tape} {q z : ℕ} {S : Fin n → Finset Seed}
def sumGate (q z B s : ℕ) (v : DrawRanks n) (t : Tape) (S : Fin n → Finset Seed)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n)))
    (f : (Fin n → Finset Seed) → Finset (Fin n) → ℚ) :=
  ∑ r∈(menu q z s v A Y).filter (fun r => ∀ k,K=some k → k=first r),
    f (sieve S (gate (goal B t) s A Y r)) (final r)

def mass (S : Fin n → Finset Seed) (p : Bonus n → (Fin n → Seed) → Prop) :=
  avg (fun b => ∑ x∈Fintype.piFinset S,Masks.ind (p b x))

theorem avgLinear {I J : Type} [Fintype J] (R : Finset I) (f : I → J → ℚ) :
    avg (fun j => ∑ i∈R,f i j)=∑ i∈R,avg (f i) := by
  simp only [avg,←sum_div];rw [sum_comm]

theorem branch (p : Bonus n → (Fin n → Seed) → Prop)
    (g : Finset (Fin n) → Bonus n → (Fin n → Seed) → Prop)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n)))
    (l : s≤32) (h : B≤44)
    (u : ∀ b x,p b x → block q z s (refresh v b) (play ∘ shifts b x) (goal B (shift b t)) A Y ∧
      (∀ k,K=some k → k=central (play ∘ shifts b x) (goal B (shift b t)) s A) ∧
      g (central (play ∘ shifts b x) (goal B (shift b t)) (s+4) A) b x) :
    mass S p ≤ sumGate q z B s v t S A Y K (fun D j => mass D (g j)) := by
  let R := (menu q z s v A Y).filter (fun r => ∀ k,K=some k → k=first r)
  let f := gate (goal B t) s A Y
  let P := fun r b => ∑ x∈Fintype.piFinset (sieve S (f r)),Masks.ind (g (final r) b x)
  change _ ≤ ∑ r∈R,avg (P r)
  rw [←avgLinear R P]
  apply avgMono
  intro b
  have bound : jointCount S (p b) ≤ ∑ r∈R,jointCount (sieve S (f r)) (g (final r) b) := by
    refine splitCount S _ R f (fun r => g (final r) b) ?_
    intro x m
    obtain ⟨a,j,k⟩ := u b x m
    obtain ⟨r,w,u0,u1,u2⟩ := freshChoice l h a
    exact ⟨r,mem_filter.mpr ⟨w,fun y e => (j y e).trans u1⟩,u0,by rw [←u2];exact k⟩
  simpa only [P,Masks.ind,sum_boole,jointCount,Nat.cast_sum] using
    (Nat.cast_le.mpr bound : (jointCount S (p b):ℚ) ≤ _)
#print axioms branch
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

