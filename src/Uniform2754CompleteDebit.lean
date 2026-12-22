import Uniform2754CompleteEnlarge
import Uniform2754ChainRepairPhysicalLedger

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

namespace Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _
open Coins.Account PhysicalRanks Paired Wide.Repair.Hybrid

def active (c : Fin n → Account) (z : Lanes n) :=
  univ.filter fun i => z i ≠ .none ∧ c i = .ordinary .fresh

/-- The new price affects fresh lanes only on their first activation. -/
def debit (N : ℕ) (c : Account) (s : ℕ) (p : Lane) (d : ℚ) :=
  if p ≠ .none ∧ c = .ordinary .fresh then d * 2^46 else reserve N c s p

def total (N : Fin n → ℕ) (c : Fin n → Account) (s : ℕ) (d : Fin n → ℚ) (z : Lanes n) :=
  ∏ i, debit (N i) (c i) s (z i) (d i)

theorem expandTotal (S : Fin n → Finset Seed) (c : Fin n → Account)
    (s : ℕ) (d : Fin n → ℚ) (z : Lanes n) :
    (∏ i ∈ active c z,d i) *
      (∏ i,reserve (expand S (active c z) i).card (c i) s (z i)) =
      total (fun i => (S i).card) c s d z := by
  rw [active,prod_filter,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : z i ≠ .none ∧ c i = .ordinary .fresh
  · have no : Account.far (c i) (Account.earliest s (z i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have a := Account.due e
      rw [h.2] at a
      exact a
    rw [debit,if_pos h,if_pos h,reserve,if_neg h.1,Account.price,no,if_neg (by decide),h.2]
    rfl
  simp only [debit,expand,mem_filter,mem_univ,true_and,if_neg h,one_mul]

theorem readyExpand {S : Fin n → Finset Seed} {c : Fin n → Account}
    (initial : ∀ i,Account.ready w s (S i) (c i)) (z : Lanes n) :
    ∀ i,Account.ready w s (expand S (active c z) i) (c i) := by
  intro i
  unfold expand
  split
  · rename_i h
    rw [(mem_filter.mp h).2.2]
    exact fun _ _ => True.intro
  exact initial i

#print axioms expandTotal
#print axioms readyExpand
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
