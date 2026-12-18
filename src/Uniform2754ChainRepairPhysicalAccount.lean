import Uniform2754ChainRepairPhysicalDepart
import Uniform2754ChainRepairPhysicalTiming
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
open PhysicalRanks Paired Wide.Repair.Hybrid

inductive Account where
  | ordinary (c : Credit)
  | marked (u : Visit) (M : ℚ)

namespace Account
def valid (w : Contacts.Path) (d : ℕ) (D : Finset Seed) : Account → Prop
  | ordinary (.pin _ _ _) => False
  | ordinary c => c.holds w d D
  | marked u M => u.date < d ∧ Stored play w D u.date u.grade M

def fee : Account → Bool → ℚ
  | ordinary c,b => c.fee b
  | marked u M,b => u.fee M b

def hot : Account → Bool
  | ordinary c => c.hot
  | marked _ _ => false

def distant (k : ℕ) : Account → Prop
  | ordinary (.gone d _) => d+12≤ k
  | marked u _ => u.date+13≤ k
  | _ => False

def price (c : Account) (b : Bool) := if b then c.fee true/3 else c.fee true
variable {D : Finset Seed} {d : ℕ} {r : Run} {u : Visit} {M : ℚ} {c : Account}

theorem afterDirect (s : ℕ) (r : Run) (M : ℚ)
    (p : Credit.holds w (s+4) D (Credit.done s r M)) :
    valid w (s+4) D (.ordinary (Credit.done s r M)) := by
  unfold Credit.done at *
  split <;> rename_i h <;> first | (rw [if_pos h] at p;exact p) | (rw [if_neg h] at p;exact p)

theorem pin (h : c.valid w s D) (g : c.hot=false) (b : Bool) (ord : s ≤ u.date)
    (far : b=true → distant (u.date+1+u.grade) c) (real : ∀ x∈D,u.holds (play x) w) :
    Stored play w D u.date u.grade (price c b) := by
  cases c with
  | marked v M =>
    obtain ⟨a,e⟩ := h
    cases b
    · exact e.follow (lt_of_lt_of_le a ord) u.early u.small (Subset.refl _) real
    have f : v.date+13≤ u.date+1+u.grade := far rfl
    exact e.third (by change v.date+12≤ u.date+u.grade;omega) u.early u.small (Subset.refl _) real
  | ordinary c =>
    cases c with
    | pin => contradiction
    | center => contradiction
    | fresh =>
      cases b
      · exact store (s:=u.block) (d:=u.slot) u.small real (fun _ l _ e => freeClub u.early l e)
      exact False.elim (far rfl)
    | gone i m =>
      change i ≤ s ∧ Depart w D i m at h
      refine store (s:=u.block) (d:=u.slot) u.small real ?_
      intro V k n lo sm sub e
      cases b
      · exact h.2.nextMark (h.1.trans ord) u.early sm sub e
      have f : i+12 ≤ u.date+1+u.grade := far rfl
      exact h.2.lateMark (i:=u.date) (by omega) u.early sm sub e

#print axioms pin
end Account
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

