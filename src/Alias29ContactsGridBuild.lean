import Alias29ContactsGridBase
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n)
theorem physicalAmount (c : Fin n → Column) :
    (physical k hn b).pre.amount (physical k hn b).extra c =
      External.regular k n (present k b c) := by
  rw [allRegular,ordinaryMass,←throughTarget k (present k b c) (Load.capPos k)]
  have e : drawAll k (Fin n) (present k b c) = (b.1,b.2.1,b.2.2,c) := (drawAll k (Fin n)).apply_symm_apply _
  unfold through
  rw [e]
  simp only [Prefix.amount,zero_add]
  rfl

theorem physicalValue (f : ℚ → ℚ) :
    (physical k hn b).value f = avg (fun c => f (External.regular k n (present k b c))) := by
  change (guardLaw (Fin n)).ev (fun c => f ((physical k hn b).pre.amount
    (physical k hn b).extra c)) = _
  rw [guardMean]
  apply congrArg avg
  funext c
  exact congrArg f (physicalAmount k hn b c)
theorem integrated (f : Bucket n → ℚ) :
    avg (fun b : Build k n => avg (fun c => f (present k b c))) = avg f := by
  rw [decompose k (Fin n) f]
  simp_rw [avgProd]
  rfl
theorem integratedValue (f : ℚ → ℚ) :
    avg (fun b : Build k n => (physical k hn b).value f) =
      avg (fun a => f (External.regular k n a)) := by
  simp_rw [physicalValue]
  exact integrated k (fun a : Bucket n => f (External.regular k n a))
#print axioms integratedValue
end
end Short2755.Primary.RootGame.Alias29.Reentry
