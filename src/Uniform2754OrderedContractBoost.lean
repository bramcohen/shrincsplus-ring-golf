import Uniform2754OrderedContractPrice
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

def boost (x : ℚ) (p : ℚ × Op) : ℚ × Op := (x*p.1,x • p.2)

theorem boost_update (x y : ℚ) (p : ℚ × Op) (P : ℕ → Op) (m : ℕ) :
    includeSlot (boost x p) (fun d => y • P d) m =
      (x*y) • includeSlot p P m := by
  cases m <;> simp only [includeSlot,boost,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_add,mul_comm,mul_left_comm]

theorem boost_fold (R : Fin n → ℚ × Op) (w : Fin n → ℚ) (xs : List (Fin n)) (m : ℕ) :
    ((xs.map fun a => boost (w a) (R a)).foldr includeSlot emptySlots) m =
      (xs.map w).prod • (xs.map R).foldr includeSlot emptySlots m := by
  induction xs generalizing m with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons,List.foldr_cons]
    rw [funext ih,boost_update]

theorem boost_price (m : ℕ) (R : Fin n → ℚ × Op) (w : Fin n → ℚ) (T : Table) :
    foldedQuote m (fun a => boost (w a) (R a)) T =
      (∏ a, w a) * foldedQuote m R T := by
  rw [foldedQuote,boost_fold,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    ← List.prod_toFinset _ (List.nodup_finRange n),List.toFinset_finRange,foldedQuote,
    mul_left_comm]

def extra (q : Fin n → Paired.Choice) (j : Fin n) : ℚ :=
  if four q j then 4 else 1

theorem extra_product {u b : ℕ} {f : Bits 4} {g : Fin n → Status} {m : Paired.Mask}
    {l : Paired.Labeling m (Fin n)} (x : Paired.Choices g u b f (Paired.role l)) :
    (∏ j, extra (Paired.picked x) j) = Paired.Forest.Single.discount m := by
  unfold extra Paired.Forest.Single.discount
  rw [← prod_filter]
  split
  · rename_i h
    obtain ⟨a,t⟩ := existsFour (Paired.picked x) ((actualFour x).mpr h)
    have eq : univ.filter (four (Paired.picked x))={a} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun y => onlyFour x j a y.2 t,fun e => e.symm ▸ ⟨mem_univ _,t⟩⟩
    rw [eq,prod_singleton]
  rename_i h
  have eq : univ.filter (four (Paired.picked x))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun j y => h ((actualFour x).mp ⟨j,(mem_filter.mp y).2.1⟩))
  rw [eq,prod_empty]

#print axioms extra_product
#print axioms boost_price
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
