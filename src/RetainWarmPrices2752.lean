import RetainWarmShape2752
import RetainFrontProgram2752

namespace RetainWarmLink2752
open RetainFrontFields2752 (fee)
open RetainRearFields2752 (credit basic weighted)
open WarmSlot2752 (menu)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false

def bare (p : Nat → Nat) (v a b c e : Nat) : WarmDemand2752.Level :=
  ⟨v,a,b,c,e,p v⟩

def headFees (p : Nat → Nat) (far : Bool) :=
  [1,2,3,4,5,6,7].map fun j =>
    bare p (credit 8 j) (fee far j false) (fee far j true) 0 0

def tailFees (p : Nat → Nat) :=
  (List.range 8).map fun j =>
    bare p (credit 8 j) (basic 0 j false) (basic 0 j true) 0 0

def endFees (p : Nat → Nat) (d J : Nat) :=
  (List.range J).map fun j =>
    bare p (credit J j) (basic d j false) (basic d j true)
      (weighted 2 d j false) (weighted 2 d j true)

theorem near (p : Nat → Nat) : menu 0 false p = headFees p false := by rfl
theorem far (p : Nat → Nat) : menu 0 true p = headFees p true := by rfl
theorem after (p : Nat → Nat) : menu 4 false p = tailFees p := by rfl
theorem last8 (p : Nat → Nat) : menu 8 false p = endFees p 0 8 := by rfl
theorem last9 (p : Nat → Nat) : menu 9 false p = endFees p 1 8 := by rfl
theorem last10 (p : Nat → Nat) : menu 10 false p = endFees p 2 7 := by rfl
theorem last11 (p : Nat → Nat) : menu 11 false p = endFees p 3 7 := by rfl

end RetainWarmLink2752
