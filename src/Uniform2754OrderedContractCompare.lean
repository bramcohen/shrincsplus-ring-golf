import Uniform2754OrderedContractPositive
import Uniform2754OrderedContractFold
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

def Below (R S : Op) := ∀ T U : Table, 0 ≤ T → T ≤ U → 0 ≤ R T ∧ R T ≤ S U

def SlotBelow (p q : ℚ × Op) := 0 ≤ p.1 ∧ p.1 ≤ q.1 ∧ Below p.2 q.2

theorem below_mul {R S X Y : Op} (h : Below R S) (g : Below X Y) :
    Below (R * X) (S * Y) := by
  intro T U nn le
  obtain ⟨pos,bound⟩ := g T U nn le
  exact h _ _ pos bound

theorem below_extend {p q : ℚ × Op} (hp : SlotBelow p q) {P Q : ℕ → Op}
    (h : ∀ m, Below (P m) (Q m)) (m : ℕ) : Below (includeSlot p P m) (includeSlot q Q m) := by
  cases m with
  | zero => exact below_mul (h 0) hp.2.2
  | succ m =>
    intro T U nn le
    obtain ⟨pos,bound⟩ := below_mul (h (m+1)) hp.2.2 T U nn le
    obtain ⟨pos',bound'⟩ := h m T U nn le
    simp only [includeSlot,LinearMap.add_apply,LinearMap.smul_apply]
    exact ⟨add_nonneg pos (smul_nonneg hp.1 pos'),add_le_add bound
      (fun c => mul_le_mul hp.2.1 (bound' c) (pos' c) (hp.1.trans hp.2.1))⟩

theorem below_fold {I : Type} (p q : I → ℚ × Op) (h : ∀ i, SlotBelow (p i) (q i))
    (xs : List I) (m : ℕ) :
    Below ((xs.map p).foldr includeSlot emptySlots m)
      ((xs.map q).foldr includeSlot emptySlots m) := by
  induction xs generalizing m with
  | nil =>
    intro T U nn le
    simp only [List.map_nil,List.foldr_nil,emptySlots]
    split
    · exact ⟨nn,le⟩
    exact ⟨le_rfl,le_rfl⟩
  | cons i xs ih => exact below_extend (h i) ih m

#print axioms below_fold
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
