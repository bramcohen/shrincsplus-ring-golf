import Alias29ContactsGrid
import Alias29ContactsTarget
import Uniform2752FinalPProductCellBoundsB
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxRecDepth 11000
theorem ordAmount (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n) (c : Fin n → Column) :
  (physical k hn b).pre.amount (fun _ => 0) c =
   Load.unitCap k * ordinaryMass k (present k b c) := by
 have h := physicalAmount k hn b c
 have e : (physical k hn b).pre.amount (physical k hn b).extra c =
   additional k (present k b c) + (physical k hn b).pre.amount (fun _ => 0) c := by
  simp only [Prefix.amount, zero_add]
  try rfl
 rw [e, allRegular] at h
 linarith
theorem rd_ordFeeAt (k : Fin 3) (i : Fin 28) (θ : ℚ) :
  rd k i (ordFeeAt θ) =
   avg (fun a : Bucket (i.val + 1) => Moment.fee θ (Load.unitCap k * ordinaryMass k a)) := by
 unfold rd
 rw [cellMean k i (ordFeeAt θ)]
 have h : ∀ b : Build k (i.val + 1), ordFeeAt θ (physical k (Nat.succ_pos i.val) b) =
   avg (fun c => Moment.fee θ (Load.unitCap k * ordinaryMass k (present k b c))) := by
  intro b
  unfold ordFeeAt
  refine (guardMean (H := Fin (i.val + 1)) _).trans ?_
  apply congrArg avg
  funext c
  exact congrArg (Moment.fee θ) (ordAmount k _ b c)
 simp_rw [h]
 exact integrated k (fun a : Bucket (i.val + 1) => Moment.fee θ (Load.unitCap k * ordinaryMass k a))
#print axioms ordAmount
#print axioms rd_ordFeeAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
