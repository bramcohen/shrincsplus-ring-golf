import R3uVisits2752
import SignLogCapReturn2752

/-! See R3uCalls2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
attribute [local irreducible] layoutDeep
variable {D : Finset Query}

theorem requestFrame : Alias29.U2752.SignerLog.Scan.retryExtra = Alias29.U2752.LogCap.extra :=
  rfl

variable {J : Type} {l : ℕ}

def Paid.recorded (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop) : Paid J l where
  successes := a.successes
  zero t c v := a.zero t c v ∧ run t c v
  separate t c v r o good same bad := a.separate t c v r o good same bad.1

def physicalCalls (C : Calls D) : Calls D where
  ht3 := C.ht3
  ht2 d := (C.ht2 d).recorded (paidVisit (D := D) (0,0,0,d) .ht2)
  ht1 s := (C.ht1 s).recorded (paidVisit (D := D) (0,0,s) .ht1)
  ht0 b := (C.ht0 b).recorded (paidVisit (D := D) (0,b) .ht0)
  ownerExitOne := C.ownerExitOne

theorem physicalVisits (C : Calls D) : PaidVisits (physicalCalls C) where
  top _ _ _ _ z := z.2
  suffix _ _ _ _ z := z.2
  branch _ _ _ _ z := z.2

theorem paid_ext {a b : Paid J l} (s : a.successes = b.successes)
    (z : a.zero = b.zero) : a = b := by
  cases a
  cases b
  cases s
  cases z
  rfl

theorem recorded_eq (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop)
    (all : ∀ t c v, a.zero t c v → run t c v) : a.recorded run = a := by
  have same : (fun t c v => a.zero t c v ∧ run t c v) = a.zero := by
    funext t c v
    exact propext ⟨And.left,fun z => ⟨z,all t c v z⟩⟩
  exact paid_ext rfl same

theorem physical_eq (C : Calls D) (all : PaidVisits C) : physicalCalls C = C := by
  have t := fun d => recorded_eq (C.ht2 d) _ (all.top d)
  have s := fun a => recorded_eq (C.ht1 a) _ (all.suffix a)
  have b := fun a => recorded_eq (C.ht0 a) _ (all.branch a)
  unfold physicalCalls
  rw [funext t,funext s,funext b]

theorem physical_idem (C : Calls D) : physicalCalls (physicalCalls C) = physicalCalls C :=
  physical_eq _ (physicalVisits C)

theorem physical_rec0 (hb : Bank.book ⊆ D) (C : Calls D) :
    rec0 hb (physicalCalls C) = rec0 hb C := rfl

theorem physical_owner (hb : Bank.book ⊆ D) (C : Calls D) :
    Uo₀ hb (physicalCalls C) = Uo₀ hb C := rfl

#print axioms Paid.recorded
#print axioms physicalCalls

#print axioms requestFrame
#print axioms physicalVisits
#print axioms paid_ext
#print axioms recorded_eq
#print axioms physical_eq
#print axioms physical_idem
#print axioms physical_rec0
#print axioms physical_owner
end Uniform2752.Reuse.Mask.LogRows
end
