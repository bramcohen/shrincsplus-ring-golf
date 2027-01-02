import R3uPhysical2752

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

def SeparateFrom {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop) : Prop :=
  ∀ t c v r o, (a.successes t c).success r o →
    Cylinders.matchesBlock r v → ¬ run t c v

def Paid.withZeros {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop)
    (sep : SeparateFrom a run) : Paid J l :=
  ⟨a.successes,run,sep⟩

structure SeparateVisits (C : Calls D) : Prop where
  top : ∀ d, SeparateFrom (C.ht2 d) (paidVisit (D := D) (0,0,0,d) .ht2)
  suffix : ∀ s, SeparateFrom (C.ht1 s) (paidVisit (D := D) (0,0,s) .ht1)
  branch : ∀ b, SeparateFrom (C.ht0 b) (paidVisit (D := D) (0,b) .ht0)

def SeparateVisits.calls {C : Calls D} (sep : SeparateVisits C) : Calls D where
  ht3 := C.ht3
  ht2 d := (C.ht2 d).withZeros _ (sep.top d)
  ht1 s := (C.ht1 s).withZeros _ (sep.suffix s)
  ht0 b := (C.ht0 b).withZeros _ (sep.branch b)
  ownerExitOne := C.ownerExitOne

theorem SeparateVisits.visits {C : Calls D} (sep : SeparateVisits C) :
    PaidVisits sep.calls where
  top _ _ _ _ z := z
  suffix _ _ _ _ z := z
  branch _ _ _ _ z := z

theorem SeparateVisits.owner {C : Calls D} (sep : SeparateVisits C) (hb : Bank.book ⊆ D) :
    Uo₀ hb sep.calls = Uo₀ hb C := rfl

variable (hb : Bank.book ⊆ D) (C : Calls D)

def physicalTop (d : Fin 412) (x : D → Ans) :
    UpperFacts (Ut₀ hb (physicalCalls C)) d x 3 :=
  recordedTop _ hb (physicalVisits C).records d x

def physicalSuffix (s : Tail) (x : D → Ans) :
    UpperFacts (Us₀ hb (physicalCalls C)) s x 2 :=
  recordedSuffix _ hb (physicalVisits C).records s x

def physicalBranch (b : Branch) (x : D → Ans) :
    UpperFacts (Ub₀ hb (physicalCalls C)) b x 1 :=
  recordedBranch _ hb (physicalVisits C).records b x

#print axioms SeparateFrom
#print axioms Paid.withZeros
#print axioms SeparateVisits.calls
#print axioms physicalTop
#print axioms physicalSuffix
#print axioms physicalBranch

#print axioms SeparateVisits.visits
#print axioms SeparateVisits.owner
end Uniform2752.Reuse.Mask.LogRows
end
