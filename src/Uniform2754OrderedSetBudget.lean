import Uniform2754OrderedSetFit
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional



open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.Offers
  (assignmentFits assignedPrice)
open Reentry.Partial.Ordered

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.Offers
open _root_.Uniform2754.OrderedAssign.Prefix (used used_card sumUsed)

def setBudget (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  let lag := 4*B-(p.val+1)
  ∃ (A : Book n (p.val+1+lag)) (C : Book (n+1) (p.val+1+lag)),
  ∀ st : Fin n → Paired.Status,
    (∀ a,∀ u i rad paid,st a=.released u i rad paid → i<4 ∧ 4*u+i ≤ p.val ∧ Available rad i paid) →
    ∃ R : List Tile → Finset (Fin n) → ℚ,
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        setFit st p.val lag A C g (R g)) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        setBill st (p.val+1) lag g (R g)) ≤ V st

theorem setBudget.assignments {p : Fin 44} {V : (Fin n → Paired.Status) → ℚ}
    (h : setBudget n p B m V) (hi : 4*B ≤ 32) (first : p.val+1 ≤ 4*B) :
    assignmentBudget n p B m V := by
  obtain ⟨A,C,prices⟩ := h
  intro st valid
  obtain ⟨R,fit,limit⟩ := prices st valid
  refine ⟨fun g f => R g (used f),fun g hg f =>
    (fit g hg).allAssignments (by omega) (by omega) f,?_⟩
  simp only [sumToSets]
  exact limit
#print axioms setBudget.assignments
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
