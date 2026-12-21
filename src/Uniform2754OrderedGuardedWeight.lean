import Uniform2754OrderedCarrierCount
import Uniform2754OrderedGuardedMean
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

def capacity (S : Fin n → Finset Seed) (i k : Fin n) : ℚ :=
  if k=i then 2^46 else (S k).card

theorem capacityNN (S : Fin n → Finset Seed) (i k : Fin n) : 0 ≤ capacity S i k := by
  unfold capacity
  split <;> positivity

theorem capacityCount (i : Fin n) (bound : s+G ≤ 46) (pool : S i=carrierPool w s G d) :
    (∏ k,capacity S i k) = ((Fintype.piFinset S).card : ℚ) * 2^min G (d+1) := by
  have single : (∏ k : Fin n, if k=i then (2:ℚ)^min G (d+1) else 1) = 2^min G (d+1) := by
    simp
  rw [Fintype.card_piFinset,Nat.cast_prod,←single,←prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases e : k=i
  · subst k
    simp only [capacity,if_true,pool,carrierCount bound,Nat.cast_pow,Nat.cast_ofNat]
    rw [←pow_add,show 46-min G (d+1)+min G (d+1)=46 by omega]
  simp [capacity,e]

def guardedAverage (τ : Tape) (S : Fin n → Finset Seed) (F : Round n → Prop) :=
  guardedMean τ S F / (Fintype.piFinset S).card

theorem guardedWeight (i : Fin n) (bound : s+G ≤ 46) (pool : S i=carrierPool w s G d)
    (F : Round n → Prop) :
    guardedAverage τ S F / 2^min G (d+1) =
      guardedMean τ S F / (∏ k,capacity S i k) := by
  rw [guardedAverage,capacityCount i bound pool]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms guardedWeight
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
