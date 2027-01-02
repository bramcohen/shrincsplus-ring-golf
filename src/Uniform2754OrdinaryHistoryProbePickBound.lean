import Uniform2754OrdinaryHistoryProbePickPacket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)


structure Supported (K : Scheme) (T : Finset Wide.Ticket) : Prop where
  linear : ∀ {Y : Type} (s : Finset Y) (g : Y → Chart → ℚ),
    K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i)
  mono : ∀ g h : Chart → ℚ, (∀ d,respects d T → g d ≤ h d) → K g ≤ K h

theorem PricesAt.toSupported {A : Bundle H} {T : Finset Wide.Ticket} {S : Finset H}
    {K : Scheme} (a : PricesAt A T S K) : Supported K T := ⟨a.linear,a.mono⟩

theorem beginOK (ds : List (Fin 4)) (nodup : ds.Nodup) :
    Supported (beginQuote q z r m k rule n ds) (offered (fun _ => 8) (earlySlots m k ds)) :=
  (stackOK (fun _ => 8) (fun d => laterDue q z d r) rule n
    (∅ : Finset H) (earlySlots m k ds) (nodup.filter _)).toSupported

def fineSlots : List (Fin 4) :=
  match Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, Wide.deficient b 8 x i → i = d) then [d]
    else lateSlots b x [0,1,2,3]
  | none => lateSlots b x [0,1,2,3]

theorem fineOK : Supported (quoteFine q z b x rule n) (offered ceilingDepth (fineSlots b x)) := by
  have a := (stackOK ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n
    (∅ : Finset H) (lateSlots b x [0,1,2,3])
    ((show ([0,1,2,3] : List (Fin 4)).Nodup by decide).filter _)).toSupported
  unfold quoteFine fineSlots
  cases Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | none => exact a
  | some d =>
    dsimp only
    split
    · rw [offered,offered,union_empty]
      exact ⟨linearStages _ _ _ _ _ _,monoStages _ _ _ _ _ _⟩
    exact a

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)


variable {D : Type} [Fintype D] (lateRule : Rules) (fuel : ℕ)
  (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Job D H)

def physicalMenus :=
  ∑ v ∈ available D (common r b), ∑ e ∈ (retain7 q z r b m (univ.image v) k rule n ds).choices,
    e.2 * ∑ l ∈ (fine8 q z b x lateRule fuel).choices,l.2 * f v e.1 l.1

include nodup in
theorem actualMenus :
    physicalMenus q z r b m k x rule n lateRule fuel ds f =
    beginQuote q z r m k rule n ds (fun A => quoteFine q z b x lateRule fuel
      (fun B => ∑ y : Named D A.D B.D r b,packet r b A B f y)) := by
  unfold physicalMenus
  simp_rw [←jointRoles, (fineOK q z b x lateRule fuel).linear,
    (beginOK q z r m k rule n ds nodup).linear]
  apply sum_congr rfl
  intro v _
  rw [earlyEval _ _ _ _ _ _ _ _ _ _ nodup
    (fun p => ∑ l ∈ (fine8 q z b x lateRule fuel).choices,l.2 * f v p l.1)]
  apply congrArg (beginQuote q z r m k rule n ds)
  funext A
  simp_rw [fineEval]
  unfold actual roleSum
  simp_rw [(fineOK q z b x lateRule fuel).linear]
  all_goals rfl

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)


variable {D : Type} [Fintype D] (lateRule : Rules) (fuel : ℕ)
  (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Job D H)


include nodup in
theorem menusBound (K : Chart → Chart → ℚ)
    (cost : ∀ A B,respects A (offered (fun _ => 8) (earlySlots m k ds)) →
      respects B (offered ceilingDepth (fineSlots b x)) →
      (∑ y : Named D A.D B.D r b,packet r b A B f y) ≤ K A B) :
    physicalMenus q z r b m k x rule n lateRule fuel ds f ≤
    beginQuote q z r m k rule n ds (fun A => quoteFine q z b x lateRule fuel (K A)) := by
  rw [actualMenus _ _ _ _ _ _ _ _ _ _ _ _ nodup]
  apply (beginOK q z r m k rule n ds nodup).mono
  intro A hA
  apply (fineOK q z b x lateRule fuel).mono
  exact fun B hB => cost A B hA hB

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
