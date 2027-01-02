import Uniform2754OrdinaryHistoryProbePickAccepted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

theorem scoreMono (rule : ℕ → ℕ → Move) (n h k : ℕ) (g f : Scored H → ℚ)
    (le : ∀ a,g a ≤ f a) :
    scoreQuote rule n h k g ≤ scoreQuote rule n h k f := by
  induction n generalizing h k g f with
  | zero => exact le _
  | succ n ih =>
    rw [scoreQuote,scoreQuote]
    by_cases b : k=0
    · rw [if_pos b,if_pos b];exact le _
    rw [if_neg b,if_neg b]
    cases rule h k with
    | stop => exact le _
    | draw =>
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ih _ _ _ _ (fun a => le _)
    | split c =>
      dsimp only
      split
      · apply sum_le_sum
        intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        split
        · exact le _
        exact ih _ _ _ _ (fun a => le _)
      exact le _

#print axioms scoreMono
end Seam.Assignment
end

section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)
abbrev Board (H : Type) := Row H 8 → Scored H → Chart → Chart → ℚ

def menuFare (x : Row H 8) (K : Chart → Chart → ℚ) :=
  beginQuote Q z r m d s.early s.fuel7 [0,1,2,3] (fun A =>
    quoteFine Q z b x s.late s.fuel8 (K A))

def figure (near far : Board H) :=
  Reentry.avg fun x : Row H 8 => contest Q z d r s
    (fun t => menuFare (r:=r) (b:=b) d Q z m s x (near x t))
    (fun t => menuFare (r:=r) (b:=b) d Q z m s x (far x t))

def EligibleCharts (x : Row H 8) (A B : Chart) :=
  respects A (Assignment.offered (fun _ => 8) (earlySlots m d [0,1,2,3])) ∧
  respects B (Assignment.offered ceilingDepth (fineSlots b x))

structure PricedMenus (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.Accepted (D:=t.D) d q0 (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.Accepted (D:=Unit ⊕ t.D) d q0 (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B (far x t A B)

theorem amountBound (size : Fintype.card H ≤ 78) {near far : Board H}
    (cert : a.PricedMenus d q0 m near far) :
    PhysicalSum.amount (r:=r) (b:=b) d a.Z a.indexing a.centers q0 Q z m s ≤
      figure (r:=r) (b:=b) d Q z m s near far := by
  apply Reentry.avgMono
  intro x
  unfold contest
  dsimp only
  apply add_le_add
  · apply scoreMono
    intro t
    exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
      _ (near x t) (fun A B hA hB => a.earned d q0 _ _ A B size (cert.plain x t A B ⟨hA,hB⟩))
  apply scoreMono
  intro t
  exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
    _ (far x t) (fun A B hA hB => a.earned d q0 _ _ A B size (cert.shifted x t A B ⟨hA,hB⟩))

#print axioms amountBound
end BatchData
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

theorem certified (size : Fintype.card H ≤ 78) {near far : Board H}
    (cert : a.PricedMenus d q0 m near far)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s near far := by
  refine le_trans ?_ (a.amountBound d q0 Q z m s size cert)
  exact PhysicalSum.physical (r:=r) d a.Z a.indexing a.centers q0 a.noDark
    (fun _ => rfl) Q z m s R sub prior hq valid
    (fun x hx j => a.mv j _ (a.sz j (Fintype.mem_piFinset.mp (sub hx) j)))
    (fun x hx j => a.mz j _ (Fintype.mem_piFinset.mp (sub hx) j))

#print axioms certified
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
