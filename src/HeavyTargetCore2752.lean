import HeavyTargetMix2752
import HeavyRankEnvelope2752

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

namespace Target
open GuardPower.Exchange

open PhysicalRanks
variable {q : ℕ} (k : Fin 3)

def separateCore (size : ℕ) :
    (All (Fin size) → Core k) ≃ Core k × (Fin size → Core k) where
  toFun y := (y (.inl ()),fun i => y (.inr i))
  invFun p := Sum.elim (fun _ => p.1) p.2
  left_inv y := by funext i; cases i <;> rfl
  right_inv _ := rfl

def inner (D : ChargeAt k (All (Fin q))) (x : Core k) :=
  avg fun a : Fin q → Core k => avg fun y => avg fun r =>
    avg (D (Sum.elim (fun _ => x) a) y r)

theorem inner_eq (D : ChargeAt k (All (Fin q))) :
    tapeAvg k D = avg (inner k D) := by
  unfold tapeAvg
  rw [avgCongr (separateCore k q),avgProd]
  rfl

variable (w : Trials (Fin q) → ℚ) (c : ℕ) (n : Fin 5) (d : Fin n.val → ↥shifts)

def fixedTarget (x : Core k) :=
  ∑ e ∈ canonical (L:=Fin q) c n.val, inner k (envelope k w d e) x

theorem priced_eq : priced k w c n d = avg (fixedTarget k w c n d) := by
  unfold fixedTarget priced
  rw [avg_fsum]
  exact sum_congr rfl fun e _ => inner_eq k _

end Target

#print axioms Target.inner_eq
#print axioms Target.priced_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
