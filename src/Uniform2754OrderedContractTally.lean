import Uniform2754OrderedContractSeparate
import Uniform2754OrderedContractScale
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

variable (W : Fin n → ℚ) (r : Fin n → Op)

def tally (V : Finset (Fin n)) (m : ℕ) : Op :=
  ∑ T ∈ V.powersetCard m, (∏ a ∈ T, W a) • compose n (keep (V \ T) r)

variable {V : Finset (Fin n)} {a : Fin n}

theorem keep_insert (hr : ∀ i j, Commute (r i) (r j)) (ha : a ∉ V) :
    compose n (keep (insert a V) r) = compose n (keep V r) * r a := by
  have h (i j : Fin n) : Commute (keep (insert a V) r i) (keep (insert a V) r j) := by
    unfold keep
    split_ifs <;> first | exact hr i j | simp [Commute,SemiconjBy]
  have off : skipAt (keep (insert a V) r) a = keep V r := by
    funext i
    by_cases e : i=a
    · subst i
      simp [skipAt,keep,ha]
    simp [skipAt,keep,e]
  rw [peelOne _ h a,off,show keep (insert a V) r a = r a from if_pos (mem_insert_self ..)]

theorem tally_zero (hr : ∀ i j, Commute (r i) (r j)) (ha : a ∉ V) :
    tally W r (insert a V) 0 = tally W r V 0 * r a := by
  simp [tally,keep_insert r hr ha]

theorem tally_succ (hr : ∀ i j, Commute (r i) (r j)) (ha : a ∉ V) (m : ℕ) :
    tally W r (insert a V) (m+1) =
      tally W r V (m+1) * r a + W a • tally W r V m := by
  have notin {d : ℕ} {T : Finset (Fin n)} (ht : T ∈ V.powersetCard d) : a ∉ T :=
    fun q => ha ((mem_powersetCard.mp ht).1 q)
  unfold tally
  rw [powersetCard_succ_insert ha,sum_union,sum_image]
  · rw [sum_mul,smul_sum]
    congr 1
    · refine sum_congr rfl fun T hT => ?_
      have eq : insert a V \ T = insert a (V \ T) := by
        ext i
        by_cases e : i=a
        · subst i
          simp [notin hT]
        simp [e]
      rw [eq,keep_insert r hr (fun h => ha (mem_sdiff.mp h).1),smul_mul_assoc]
    refine sum_congr rfl fun T hT => ?_
    have eq : insert a V \ insert a T = V \ T := by
      ext i
      by_cases e : i=a
      · subst i
        simp [ha]
      simp [e]
    rw [eq,prod_insert (notin hT),smul_smul]
  · intro U hu T ht same
    simpa [notin hu,notin ht] using congrArg (fun S : Finset (Fin n) => S.erase a) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact notin hS (mem_insert_self _ _)

#print axioms tally_succ
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
