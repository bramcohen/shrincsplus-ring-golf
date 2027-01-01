import HeavyColumnTrial2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff
open GuardPower.Exchange
attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool)
  (f : Timeline)

open _root_.Uniform2752.Spill (hits)

def endCount (f : Timeline) := (f 10).toState.1.val

def endFlag (f : Timeline) := decide (4 ≤ (f 10).toState.2.val)

theorem draw_count (v : Trials (Fin q)) :
    (GuardPower.Exchange.centers k v).card =
      number k (unpack q v).1 (unpack q v).2 11 := by
  unfold number GuardPower.Exchange.centers
  apply congrArg Finset.card
  ext l
  simp only [hits,visit,mem_filter,mem_univ,true_and]
  <;> rfl

theorem end_count (v : Trials (Fin q)) (pos : 0 < trial s k j e b f v) :
    (GuardPower.Exchange.centers k v).card = endCount f := by
  obtain ⟨_,ok,hf⟩ := active_trial s k j e b f pos
  rw [draw_count,← hf]
  exact (Nat.mod_eq_of_lt (number_bound k _ _ ok 11 le_rfl)).symm

theorem end_state (a : Bucket q) (r : Ticket) :
    endCount (physicalPath k a r j) = (boundaryState k a r j 11).1.val ∧
      endFlag (physicalPath k a r j) = decide (4 ≤ (boundaryState k a r j 11).2.val) :=
  ⟨rfl,rfl⟩

#print axioms draw_count
#print axioms end_count
#print axioms end_state
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
