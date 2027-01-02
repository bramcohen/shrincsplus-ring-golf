import Uniform2754OrdinaryHistoryProbePickMenus
import Uniform2754OrderedFine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)

def tailQuote (ds : List (Fin 4)) :=
  stackQuotes ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n (lateSlots b x ds)

def beginQuote (ds : List (Fin 4)) :=
  stackQuotes (fun _ => 8) (fun d => laterDue q z d r) rule n (earlySlots m k ds)

theorem earlyEval (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Gain H) :
    (∑ e ∈ (retain7 q z r b m U k rule n ds).choices,e.2*f e.1) =
      beginQuote q z r m k rule n ds (actual (openOwners (Witness.block U r) b) f) := by
  rw [priceEarly]
  exact (stackOK (fun _ => 8) (fun d => laterDue q z d r) rule n
    (openOwners (Witness.block U r) b) (earlySlots m k ds) (nodup.filter _)).bill f

theorem lateEval (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Gain H) :
    (∑ e ∈ (retain8 q z b x rule n ds).choices,e.2*f e.1) =
      tailQuote q z b x rule n ds (actual (univ.filter fun i => b i=.dark) f) := by
  rw [priceLate]
  exact (stackOK ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n
    (univ.filter fun i => b i=.dark) (lateSlots b x ds) (nodup.filter _)).bill f

def quoteFine : Scheme :=
  match Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, Wide.deficient b 8 x i → i = d) then
      stages (ceilingDepth d) (catalogue d (ceilingDepth d)) (rule d) n
        (Draws.ceiling (ceilingDepth d) (catalogue d (ceilingDepth d)))
        (floorDue q z d (fineLimit b))
    else tailQuote q z b x rule n [0,1,2,3]
  | none => tailQuote q z b x rule n [0,1,2,3]

theorem fineEval (f : Gain H) :
    (∑ e ∈ (fine8 q z b x rule n).choices,e.2*f e.1) =
      quoteFine q z b x rule n (actual (univ.filter fun i => b i=.dark) f) := by
  unfold fine8 quoteFine
  split
  · rename_i d h
    conv_rhs => rw [h]
    dsimp only
    split
    · exact compiled _ _ _ _ _ _ _ _
    exact lateEval _ _ _ _ _ _ _ (by decide) _
  rename_i h
  rw [h]
  exact lateEval _ _ _ _ _ _ _ (by decide) _

#print axioms fineEval
#print axioms earlyEval
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
