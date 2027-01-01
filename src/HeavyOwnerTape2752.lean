import HeavyTargetMiddle2752
import HeavyNamedRecords2752
import Uniform2752LargeSweepFresh

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

abbrev Tape := Core k × Bool
abbrev Rest (q : ℕ) := Strip (All (Fin q)) × (All (Fin q) → Event.Other k) × Bool

def rearrange (q : ℕ) :
    ((Fin q → Core k) × Strip (All (Fin q)) ×
      (All (Fin q) → Event.Other k) × (All (Fin q) → Bool)) ≃
      (Fin q → Tape k) × Rest k q where
  toFun p := (fun i => (p.1 i,p.2.2.2 (.inr i)),p.2.1,p.2.2.1,p.2.2.2 (.inl ()))
  invFun p := (fun i => (p.1 i).1,p.2.1,p.2.2.1,
    Sum.elim (fun _ => p.2.2.2) (fun i => (p.1 i).2))
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext i
    cases i <;> rfl
  right_inv p := rfl

def readAt (D : ChargeAt k (All (Fin q))) (x : Core k)
    (a : Fin q → Tape k) (p : Rest k q) :=
  D (Sum.elim (fun _ => x) (fun i => (a i).1)) p.1 p.2.1
    (Sum.elim (fun _ => p.2.2) (fun i => (a i).2))

theorem inner_tape (D : ChargeAt k (All (Fin q))) (x : Core k) :
    inner k D x = avg (fun a => avg (readAt k D x a)) := by
  have h := avgCongr (rearrange k q) (fun p =>
    D (Sum.elim (fun _ => x) p.1) p.2.1 p.2.2.1 p.2.2.2)
  conv_lhs at h => simp_rw [avgProd]
  conv_rhs at h => rw [avgProd]
  exact h

variable (w : Trials (Fin q) → ℚ) (c : ℕ) (n : Fin 5) (d : Fin n.val → ↥shifts)

def due (x : Core k) (a : Fin q → Tape k) :=
  ∑ e ∈ canonical (L:=Fin q) c n.val, avg (readAt k (envelope k w d e) x a)

theorem tape_eq (x : Core k) : fixedTarget k w c n d x = avg (due k w c n d x) := by
  unfold fixedTarget due
  rw [avg_fsum]
  exact sum_congr rfl fun e _ => inner_tape k _ x

end Target.Owners

#print axioms Target.Owners.inner_tape
#print axioms Target.Owners.tape_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
